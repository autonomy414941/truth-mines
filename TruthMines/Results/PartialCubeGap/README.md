# Ample completions of partial cubes have unbounded additive cost

[Chepoi, Knauer and Philibert](https://arxiv.org/pdf/2007.12527#page=2) ask in the introduction to *Ample completions of oriented matroids and complexes of uniform oriented matroids* whether every partial cube of VC dimension $d$ is contained in an ample class of VC dimension at most $d+c$ for an absolute constant $c$.

**No.** For every $n$ there is a partial cube of VC dimension $3n$ for which every ample superclass has VC dimension at least $4n$. See `TruthMines.Results.PartialCubeGap.partial_cube_gap` in [Solution.lean](Solution.lean).

A row is the set of its positive coordinates. The input graph has one vertex per row and edges at Hamming distance one. [Paths.lean](Paths.lean) gives, between every two rows, a path inside the class of length exactly the size of their symmetric difference. The empty row is present and each coordinate occurs. As in the question on p. 2, the extension adds rows on the same coordinates. Ampleness means equality of the numbers of rows and shattered sets, as in [Section 2.3.3](https://arxiv.org/pdf/2007.12527#page=7). Definition 6 there reserves “ample completion” for equal dimension. We allow any increase and lower-bound its size.

The multiplicative question on p. 2 remains open. This also leaves aside Conjecture 1 on tope graphs of complexes of oriented matroids.

## Why the gap grows

[Example 5](https://arxiv.org/pdf/2007.12527#page=23) of Chepoi, Knauer and Philibert already gives a partial cube of VC dimension three requiring four. The difficulty in taking products is that an ample extension can use a **different** extra direction in every section. We build a partial cube of VC dimension three that forces an entire copy of the example to see the same shattered mask in another factor.

### A five-site example

[Seed.lean](Seed.lean) removes two stars with opposite centers from the five-cube. In the first two coordinates one star varies a single bit at a time, and the other does so in the remaining three. Translate to keep the empty row. The kernel checks the shortest-path criterion, VC dimension three, 25 rows, 26 shattered sets and VC dimension at least four after any single addition. Thus every ample extension has VC dimension at least four.

### Keeping the dimension while forcing a monochromatic projection

Fix a finite color palette. We build a partial cube $B$ such that in every coloring of its rows the rows of some one color project onto a family containing the five-site example.

Use $p^2$ points and the $p^2$ nonvertical lines of an affine plane over a sufficiently large prime field. Label each point–line incidence by a row of the example. By the [incidence count](../ExtremalCover/Counting.lean), we can ensure that every $Ap$ points see all labels along at least one line, where $A$ depends only on the number of labels. Give each line a separate five-site block. Each point prescribes its label on each incident line and the empty row on the rest. A most frequent color among the point rows occurs at least $Ap$ times when $p$ is large enough. This proves the projection property in [Focusing.lean](Focusing.lean), provided the point rows can be included in a partial cube of VC dimension three.

Include the local graph on each block with zeros elsewhere. Order the blocks. For each point, choose on each block a chain from the empty row to the prescribed row inside the local graph. Include the rows satisfying both rules below for this point.

* The restriction to each block lies on the chosen chain.
* After any block that has yet to reach its prescribed row, at most one later block is nonempty.

[Chains.lean](Chains.lean) and [Assembly.lean](Assembly.lean) give the construction. The space after an unfinished block lets the path preserve any one chosen block.

**Shortest paths.** For two rows built from one point, consider the last block of disagreement. The larger chain element can lose a site toward the smaller one. Having two later nonempty blocks would force both elements to be the prescribed row. For different points there is at most one common nonempty block, since two distinct points lie on at most one common line. Reserve that block and shrink the last occupied block outside it. When only the reserved block remains, use its local graph. [AssemblyPaths.lean](AssemblyPaths.lean) checks that a move toward the other row is possible at one endpoint of every distinct pair.

**Shattering.** A shattered set meeting two blocks cannot use two sites in one of them. With a fixed positive site in the other block, opposite singleton patterns on that pair would have to occur on one chain, since two lines share at most one point. Three different blocks are also impossible. Making the last two selected sites positive determines the point and forces the first block to be finished. Its selected bit therefore cannot vary. See [AssemblyRank.lean](AssemblyRank.lean).

### Induction on products

Let $C$ be the previous class and suppose every ample extension has dimension at least $k$. Construct $B$ with one color for each subset of the coordinates of $C$. The Cartesian product $C\times B$ is isometric and has VC dimension three greater than $C$ by [Products.lean](Products.lean).

In any ample extension, fix a row $y$ in the second block. The resulting section on the first block is an ample extension of $C$. Color $y$ by a shattered set $S$ of size at least $k$ there. A monochromatic projection now realizes every five-site example row together with every labeling of $S$.

Pass to the upper endpoints of edges in a direction of $S$. To preserve any prescribed labels on the remaining sites, work on the face fixing those labels. Both values occur in the chosen direction there, so extremality supplies an edge. The endpoint family is extremal and its VC dimension drops by at least one. After all $|S|$ steps, projection onto the five sites gives an ample extension of the example, hence has dimension at least four. [Projection.lean](Projection.lean) and [Lift.lean](Lift.lean) give the lower bound $|S|+4$. Iteration from the zero-dimensional cube proves the theorem.
