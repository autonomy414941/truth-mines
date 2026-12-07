# A 4.235 upper bound for the growth constant of square-lattice polyominoes

Let $a_n$ count edge-connected sets of $n$ square-lattice cells up to translation. Rotations and reflections are distinct whenever they give different translation classes. The certificate proves

$$
                 \lambda_2=\lim_{n\to\infty} a_n^{1/n}<\boxed{\frac{847}{200}=4.235}.
$$

This improves the previous certified upper bound $4.258$ by **0.023**. The lower-bound calculation of Barequet, Rote and Shalah reports a width-27 numerical eigenvalue estimate of $4.002537727$ and a certified value of $4.00253176$. [Previous upper certificate](../klarner-polyomino-constant/README.md) · [2016 paper](https://geometry.stanford.edu/lgl_2024/papers/brs-lg4iubgcp-16/brs-lg4iubgcp-16.pdf) · [Authors' numerical and certified values](https://barequet.cs.technion.ac.il/lambda.html)

## Reusable core & next barrier

When two connected pieces are grown in order, an occupied cell of the first piece forbids its entire closed neighbourhood in the second piece, except for cells reserved at the start. Bounds on the two pieces with *additional cells forbidden* then bound their joint contribution. The formula below uses only upper bounds, including for the restricted pieces. It can be inserted into a positive counting argument at any cut with two or more nonempty children.

The certificate retains one ordered pair per cut. With three pieces it allows the third to range independently, and even for a pair it remembers only the first successful test in a short list. Bounding several simultaneous contacts with a compact certificate is the next barrier for this method. The exact constant and a stronger cylinder lower bound remain open.

## An inequality for compatible pairs

Give finite families of first and second pieces nonnegative weights. Write $A,B$ for upper bounds on their respective total weights. Choose cells $p_1,\ldots,p_k$ in the coordinates of the first piece. Suppose that whenever a first piece contains $p_\ell$, the total weight of the second pieces compatible with it is at most $b_\ell$. Let $a_\ell$ bound the weight of first pieces avoiding all of $p_1,\ldots,p_\ell$. Define

$$
  h_0=0,\quad h_\ell=\max(h_{\ell-1},\min(B,b_\ell)),
  \qquad u_0=A,\quad u_\ell=\min(u_{\ell-1},a_\ell).
$$

The sum of product weights over compatible pairs is at most
$$
       \sum_{\ell=1}^{k}(h_\ell-h_{\ell-1})u_{\ell-1}
                   +(B-h_k)u_k.                                      \tag{1}
$$

Indeed, for a fixed first piece let $j$ be the first test cell it contains. Its compatible second weight is at most $h_j$, or at most $B$ if it misses every test. Decompose this upper bound into its nonnegative increments. The increment $h_\ell-h_{\ell-1}$ is charged only to first pieces missing the first $\ell-1$ test cells. The last increment is charged only to pieces missing all tests. Summing proves (1). For a single test the saving over $AB$ is exactly $(A-a_1)_+(B-b_1)_+$, where $x_+=\max(x,0)$.

## The lattice cut

For finite disjoint lattice sets $O,H$ with $O\ne\varnothing$, consider finite connected $X\supseteq O$ avoiding $H$, with weight $z^{|X|}$. A decision at a free cell partitions the family according to occupancy. If $H$ contains the exterior vertex boundary of $O$, the total is at most $z^{|O|}$. At a cut, delete a specified block $D\subseteq O$ and partition $O\setminus D$ into disjoint nonempty connected groups $G_i$. Some free sites adjacent to the groups may be assigned to them, at most once per site. Write $T_i$ for the sites assigned to group $i$. Every neighbour of $D$ outside $O\cup H$ must be adjacent to a group. The checker tests these conditions from the lattice coordinates.

For a completion $X$, reserve the seeds $G_i\cup(T_i\cap X)$ before growing any piece. The seeds are disjoint and each is connected. Every component of $X\setminus D$ contains a seed. If $D$ is empty this follows from connectivity of $X$. Otherwise such a component meets a neighbour of $D$ in $X\setminus D$. This neighbour belongs to a group or touches one. Grow the first seed to exhaustion by adding adjacent unclaimed cells in $X\setminus D$, then the next, and so on in a fixed order. All cells are assigned. Union of the ordered pieces with $D$ recovers $X$, so counting possible tuples gives an upper bound. Each piece avoids the original bans, the other occupied cells of $O$, and the sites assigned to other groups. For a one-group peel, all components of the remainder meet the same connected seed. The remainder is therefore connected and the area decreases by $|D|$.

For the pair selected in a particular cut, grow piece $i$ before piece $j$. If $p$ belongs to piece $i$, piece $j$ avoids
$$
            Q(p)=\bigl(\{p\}\cup N(p)\bigr)\setminus(G_j\cup T_j),
$$
where $N(p)$ consists of the four nearest neighbours. The pieces are disjoint. Any other cell of $Q(p)$ later assigned to $j$ would still have been unclaimed and adjacent to $p$ when growth of $i$ finished. This proves the contact implication used in (1). The reserved sites are removed even when their actual occupancies are unknown.

For example, place seeds at 0 and 3 on a horizontal four-cell segment. The candidate pieces $\{0,1\}$ and $\{2,3\}$ are disjoint. If cells 1 and 2 are unreserved, growing the first piece to exhaustion also takes cell 2. Thus the test at 1 rules out this tuple even though an overlap test would accept it.

For each pivot, a catalogue placement bounds piece $j$ with the extra bans $Q(p_\ell)$. Another placement bounds piece $i$ with the cumulative bans $\{p_1,\ldots,p_\ell\}$. Every placement carries the required occupied footprint *exactly* to the actual one under a lattice isometry and puts its forbidden sites inside the bans available to that factor. Thus it bounds that factor at every area cutoff. Different placements can use different base patterns, orientations and additional bans. Extra bans in the parent suppress impossible occupied branches and pass to all surviving factors.

## From finite rows to all areas

For state $s$ let $o_s=|O_s|$ and let the tabulated integer divided by $10^{12}$ be $y_s$. Its ordinary weight at activity $z$ is $w_s=z^{o_s}y_s$. Each leaf with deleted or terminal area $d$ and child footprints of sizes $o_j$ contributes the relative factor $z^{d+\sum_j o_j-o_s}$. Every exponent is checked to be nonnegative. The two restricted weights for each pivot have the same occupied sizes as their direct counterparts. Formula (1) is homogeneous of degree one in each of the two families of bounds, so this normalization applies to contact terms as well. The checker clears a common denominator and verifies that every row sum is strictly smaller than $y_s$.

At cutoff zero every completion family is empty. Induct on the area cutoff $M$, and within one cutoff on the finitely many ordinary weights $w_s$ in increasing order. At a cut with at least two children, every image part has area at most $M-1$. Enlarge to all such child completions and apply (1) with the catalogue bounds supplied by induction, multiplying by independent bounds for any other child. The same smaller-area argument works for a unary term with positive area shift. A zero-shift unary term has $w_{\rm child}<w_s$ because its row is strict and all contributions are nonnegative. Its bound is available at the same cutoff. Terminal leaves need no induction. This proves the bound for each state uniformly in $M$.

Place the lexicographically least cell of any fixed polyomino at the origin. The root requires the origin and forbids only lexicographically earlier cells. The root bound therefore gives $\sum_{n\ge1}a_n z^n\le w_{\rm root}$. All verified inequalities are strict and their sides are continuous in $z>0$ with the same normalized weights and placements. They persist at some $z'>z$. Convergence there gives $\lambda_2\le 1/z'<1/z$.

## Certificate and replay

Run the standard-library checker from this directory.

```sh
python3 -E -B -O verify_contacts.py
```

The integer replay verifies **289,881 strict rows** with 6,403,277 monomials and 15,362,726 direct lattice placements. It checks 2,175,518 coupled terms using 5,363,232 pivots and 10,726,464 additional restricted placements. The smallest normalized row slack, in the units of $y_s$, is the positive rational

$$
   \frac{85062577753135995555357130237179499}{1736129780000000000000000000000000000000000}.
$$

The certificate reuses the occupied and forbidden masks and local cut trees in the [earlier grammar](../klarner-polyomino-constant/grammar.json.gz). Its [geometry routines](../klarner-polyomino-constant/verify.py) check the connected groups, assignments and block exits. The old numerical weights are unnecessary for replay. Each row of `states.tsv.gz` gives the base name, normalized integer weight, and coordinate pairs for additional forbidden cells. The first state is the root. `rate.txt` gives the numerator and denominator of the claimed growth bound.

`placements.xz` stores one little-endian unsigned 32-bit integer per direct child in the tree traversal. Dividing by eight gives the zero-based state index. The remainder selects one of the eight square-lattice orientations. The translation is fixed by matching the lexicographically first occupied cells *after* applying that orientation. `contacts.xz` has one tag per surviving monomial. Zero uses the ordinary product. Otherwise the tag is $1+3i+j$, followed by a one-byte pivot count. Each pivot carries two signed one-byte parent coordinates and two unsigned 32-bit placement codes, for the cumulative first-piece restriction and the second-piece neighbourhood restriction.

To find the witness, we started from the previous catalogue, compared all eight orientations of patterns with the same occupied footprint, and propagated additional known empty cells. Preliminary row weights ranked valid placements. For each ordered pair of children, the search compared up to three pivot restrictions, scored their cumulative effect in (1), and retained one ordered pair. Iterating the resulting rows supplied candidate weights on the integer grid. Replay reconstructs the trees and tests the selected placements directly from their coordinates.

The replay also checks three corrupted certificates. A root weight of one grid unit fails its row inequality. A replacement reference with the right occupied footprint and an unavailable forbidden cell fails the placement check. Replacing the first contact pivot by a distant cell leaves the recorded restricted placement without a justified ban. The [prior-art log](prior-work.md) records the opening and closing venue searches.
