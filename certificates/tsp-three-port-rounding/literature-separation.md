# Unique optima beyond the two cited subclasses

Here are two explicit 28-city metrics, not just local distinctions.
Use Q=K4, vertices 0,1,2,3, and put a seven-slot block at each vertex;
city number is 7 times the vertex label plus the local slot label.
Connect the ports in increasing order of neighboring K4 labels.
At each block the fixed unit edges are 34 and 56.

## Half-integral instance with a JKW degree cut

Use residual half edges 04,06,12,15,23,36,45 and no other residual
edges. They form an odd 7-cycle. The local cut rule holds and gluing
makes x globally feasible. For each pair of distinct cities set

    c_e = 8 + [x_e=0] - [x_e=1].

All costs lie in [7,9], so all triangle inequalities on distinct
cities are strict. Since every subtour point has total mass 28,
the constant adds the same objective value to every point;
each remaining term is minimized by x. Equality fixes its zero and
unit coordinates. The remaining support in each block is an odd
cycle, whose degree-one equations fix the halves uniquely. Thus x
is the unique optimum. Its half edges are not disjoint triangles.

In the doubled multigraph of Jin–Klein–Williamson, take root city 0.
The root-excluded tight set

    {1,2,8,9} union {14,15,...,27}

is critical. In the hierarchy of critical cuts its five children are

    {8,15}, {1,14,17,18,19,20}, {9,22}, {16,23}, {2,21,24,25,26,27}.

Contract each child and the exterior. The resulting graph is a
simple 4-regular graph on six vertices (K6 minus a perfect matching),
so this is a degree cut by [their Definition 6](https://arxiv.org/pdf/2211.04639).
Fact 4 therefore excludes this unique half-integral optimum from
their cycle-cut class. The verifier enumerates all 55 root-excluded
tight cuts: in the connected 4-edge-connected doubled support, a
4-edge cut has two connected sides (each disconnected
part would contribute a separate cut of size at least 4). Enumerate
every support deletion whose lane count is 4, recover the sides,
and retain only cuts of actual lane count 4. This replay directly
checks the noncrossing hierarchy and its contracted 12-edge graph.

## Non-half-integral unique optimum

Use residual quarters 01:2, 13:2, 04:1, 05:1, 23:1, 36:1,
45:3, 26:3 (and exact unit edges as above). Each local internal set of
four slots has tight cut capacity 2. Let these four sets of cities
be R_j and use the complete metric

    c_e = 8 + [x_e=0] - [x_e=1] + sum_j [e crosses R_j].

All costs lie in [7,11], so the triangle inequalities on distinct
cities are strict. Minimizing each term forces the zero/unit
coordinates and all four tight cuts. In a block the tight cut forces
y_01=1/2. In its residual support the degree equations force
y_13=1-y_01, y_04=y_05=(1-y_01)/2, y_45=1-y_04,
y_23=y_36=y_01/2, and y_26=1-y_23. Thus the optimum is unique
and is not half-integral. These two witnesses establish a strict
non-inclusion for the classes requiring the stated optimal half
supports (including Boyd–Carr's triangle-point theorem and the
JKW cycle-cut theorem), not a comparison against every subsequent
subclass result and not a claim of priority.
