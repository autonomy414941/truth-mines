# A square-root lower bound for covers by extremal classes

[Moran and Warmuth, Section 5](https://arxiv.org/pdf/1506.00165#page=22) propose the following route to linear sample compression. Cover each maximal class of VC dimension $d$ by $\exp(d)$ extremal classes of VC dimension $O(d)$. Then a short side message specifies the class whose compression scheme to use. [Chepoi, Knauer and Philibert](https://arxiv.org/pdf/2007.12527#page=2) also describe this covering approach.

**No bounds on both the number and the dimension of the pieces in terms of $d$ alone are possible.** Even at $d=3$, for each fixed dimension budget $k$, the number of pieces required grows at least as $c_k\sqrt{N}$ along a sequence of domain sizes $N$ tending to infinity.

[Solution.lean](Solution.lean) proves `TruthMines.Results.ExtremalCover.extremal_cover_lower_bound`. For each $k$ there are positive integers $A,B$ and arbitrarily large integers $p$ with the following properties.

* There is a binary class $C$ on $N=Bp^2$ coordinates of VC dimension three. Every proper superclass on the same coordinates has higher VC dimension.
* There is a set $H\subseteq C$ of $p^2$ rows such that every extremal class $D$ of VC dimension at most $k$ satisfies $|D\cap H|<Ap$.
* Any cover of $C$ by such classes has at least $p/A$ members. They can overlap and include arbitrary rows outside $C$.

Extremality means equality between the number of rows and the number of shattered sets. The result rules out this particular route to the Floyd–Warmuth conjecture. The conjecture itself remains open.

## Why multiple pieces matter

[Chase et al., Theorem A](https://proceedings.mlr.press/v247/chase24a/chase24a.pdf) give an exponential dimension lower bound for one extremal superclass. [ExtremalEmbedding](../ExtremalEmbedding/README.md) shows that even at input VC dimension at most three the cost of one superclass is unbounded. A cover could split all the rows witnessing that obstruction across different pieces. Here every sufficiently large subset of $H$ contains a full copy of the obstruction on some block of columns.

## Construction

Fix the [obstruction matrix](../ExtremalEmbedding/Induction.lean) $Z$ for dimension $k+1$. It has $m>0$ rows, has no four-by-four submatrix with zeros exactly on the diagonal (a four-crown), and requires VC dimension at least $k+1$ in every extremal realization, even on selected coordinates. Put $A=2m(m-1)+1$.

Take the $p^2$ points of the affine plane over a prime field of order $p\ge A$ and its $p^2$ nonvertical lines. Label each point–line incidence by a row of $Z$.

**Choosing the labels.** We need every $Ap$ points to see all $m$ labels on at least one line. Failure gives a set of $Ap$ points and a choice of one avoided label per line. There are at most $(2m)^{p^2}$ such choices. For each, the fraction of all labelings avoiding the specified labels is $((m-1)/m)^{Ap^2}$ since each selected point lies on $p$ lines. The product is less than one by $2m(m-1)^A<m^A$. [Counting.lean](Counting.lean) does this counting entirely in natural numbers.

**Encoding points.** Give each line its own block of columns indexed by the columns of $Z$. A point on a line reads its assigned row of $Z$ on that block. A point off the line reads zeros. A private column for each point distinguishes the rows. Thus $B$ is one plus the number of columns of $Z$.

**Controlling VC dimension.** In a four-crown the rows are distinct and each column has three positive entries, excluding private columns. Any two columns have two common positive rows, so their lines coincide. The crown would therefore occur in $Z$. [Plane.lean](Plane.lean) proves this and the realization property. The absence of a four-crown rules out shattering four sites, since shattering would give all four co-singletons.

**Counting a cover.** Extend the point rows $H$ to a maximal class $C$ of VC dimension three. [Maximal.lean](Maximal.lean) uses that adding one row raises VC dimension by at most one. A covering piece containing $Ap$ points would realize $Z$ on a line block, exceeding the dimension budget. Summing the intersection sizes over the cover gives the claimed lower bound.
