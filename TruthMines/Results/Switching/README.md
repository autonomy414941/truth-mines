# A counterexample at smaller Shannon OR-capacity exactly six

[Zeiss, Section 6](https://arxiv.org/pdf/2610.41977#page=15) asks whether
the rule for the categorical product can fail when the smaller factor
capacity is exactly 3, 4, 5 or 6. The theorem `threshold_six` in
[Solution.lean](Solution.lean) (specified as `Claim.threshold_six` in
[Statement.lean](Statement.lean), using [Capacity.lean](Capacity.lean))
settles the case **6**. There is a finite
simple graph $G$ satisfying

$$
 C_{\rm OR}(G)>6=C_{\rm OR}(K_6),\qquad C_{\rm OR}(G\times K_6)<6.
$$

Edges denote distinguishable inputs. The categorical product requires
an edge in both factors. In an OR code, two messages need an edge in
at least one position. Accordingly `orCapacity` uses the project's
[Shannon capacity](../../Core/Combinatorics/StrongProductCapacity.lean)
of the complementary graph. [Simonyi](https://arxiv.org/abs/1911.00944)
studied this version of Hedetniemi's conjecture. Zeiss's Theorem 1
gives complete-factor counterexamples at every integer from seven
onward. His Theorem 2 gives two factors with capacities strictly
between five and six and a separate range of real thresholds above
six. The cases 3 through 5 and the asymptotic question in his
Conjecture 2 remain open here.

## The obstruction at six

Start with $U=U_6$ of [Zeiss, Appendix E](https://arxiv.org/pdf/2610.41977#page=26),
the binary orthogonality graph on the 32 odd-weight vectors in six
dimensions. Let $D$ be its complement joined to one extra vertex.
In $U\vee D$ the 32 diagonal pairs plus the six unit vectors paired
with the extra vertex give 38 messages. Thus the disjoint sum has
OR-capacity at least $\sqrt{38}>6$. But $U$ contains a six-clique,
which survives the categorical product with $K_6$. The ordinary
binary rank-six fit is tight.

We replace $U$ by a graph $L$ mapping to $U$. It retains enough of
the paired code while admitting binary fits with mean demand
**strictly greater than one at every vertex** in the same six
dimensions. The new $G$ is $L\sqcup D$.

## Retaining the code

The construction adapts the use of palettes and hat guessing in
[Steiner, Section 3](https://arxiv.org/pdf/2608.02522#page=8) for
multicolor Ramsey numbers of odd cycles. Here the predictions control
the binary representation. We use a polynomial loss in the word count
with a large constant exponent.

Order the 38 messages arbitrarily. Denote the two letters of message
$a$ by $u(a),d(a)$. For a word $x$ of length $n$ on this alphabet,
let $P_a(x)$ be the set of positions of $a$. A vertex of $L$ is
$(i,x)$ with label $x_i$ and vector $u(x_i)$.

1. For some fixed $k$, whenever $P,Q$ have at least $k$ positions
   in **each** difference, one can predict from $x$ a list of letters
   of $y$ in $P\setminus Q$, and from $y$ a list of letters of $x$ in
   $Q\setminus P$. At least one prediction succeeds. Both predictors
   know $P,Q$. To see this, on one side read 38 letters as a string
   $s$. On the other side read a letter $y_T$ for every function $T$
   from strings to letters. Guess $T(s)$ at these positions. For
   fixed $y$ fewer than 38 strings can fail everywhere, since a
   function mapping any 38 strings onto all letters is among the tests.
   Allocate a distinct position to each such string to guess in
   reverse. See [Hats.lean](Hats.lean).
2. Keep more than $36^n$ words for which the two palettes for each
   letter are equal or have these large differences. Color the position
   sets by size and greedily avoid pairs differing by at most $k$
   insertions and $k$ deletions. This costs polynomially many colors in
   $n$. Keep a largest class of the joint coloring for all 38 letters
   ([Palette.lean](Palette.lean), [Words.lean](Words.lean)).
3. For distinct retained words $x,y$ take the largest letter $a$ whose
   palettes differ. At a successful prediction, one letter is $a$ and
   the other strictly smaller. If the two $U$ vectors are orthogonal,
   connect $(i,x)$ and $(i,y)$ in $L$ at this position $i$. Use all
   such edges, also allowing words outside the class. Otherwise the
   corresponding pair is an edge of $D$. Sending the $n$ lifted
   letters and then the $n$ partner letters gives more than $6^{2n}$
   messages ([Lift.lean](Lift.lean)).

## A strict binary bound

Select $z=(i,x)$ with label $a$. Discard vertices of higher label.
Among the vertices of label below $a$, every edge preserves $P_a$.
In each block of constant $P_a$, all neighbors of $z$ have the very
same label, given by its prediction. Edges between two vertices with
label $a$ are impossible.

In each block change binary coordinates to send the vector of the top
label to $e_0$. Arrange that the predicted neighbor vector has equal
entries in positions 1, 2 and 3. This is possible by binary orthogonal
transvections. Once the first coordinate is zero, the vector on the
other five coordinates is either all ones or can be moved to a unit
vector in position 5. See [Align.lean](Align.lean). Top vertices
use $e_0$ across all blocks. At $z$ we can now add a second row
$e_1+e_2$ and a second column $e_1+e_3$. They pair to one, vanish
against each neighbor and pair to zero with $e_0$. This gives
identity diagonal blocks and zero blocks on edges
([Star.lean](Star.lean)).

The demand $d_z(v)$ is two at $z$, zero above its label and one
elsewhere. With $N=|L|$, weight the choice of $z$ by
$p_z=(N+1)^{\mathrm{label}(z)}$. Writing $R=\sum_z p_z$, every
$v$ satisfies $\sum_z p_z d_z(v)\ge R+1$. Its own weight exceeds
the total weight of all lower labels ([Average.lean](Average.lean)).

## Combining the bounds

On $G\times K_6$ extend each fit using the six standard basis
vectors on the $D$ side with demand one. Write $b(v)$ for the
resulting weighted sum of demands. For any length-$l$ code $C$,

$$
  \sum_{x\in C}\prod_i b(x_i)\le (6R)^l.
$$

Indeed for a fixed choice of fit per position the tensor rows and
columns pair to an identity of order the sum of products of demands.
Average the rank bound over independent choices
([Fit.lean](Fit.lean)).

For the real bound, assign vectors with a common coordinate one,
orthogonal on edges and with squared norm $t(v)$ equal to six on the
$L$ side and five on the $D$ side. The first uses the complete factor,
the second uses the character formula of Zeiss plus the extra vertex
([Characters.lean](Characters.lean), [Vectors.lean](Vectors.lean),
[Product.lean](Product.lean)). Sum the tensor vectors of the code.
The common coordinate is $|C|$. The squared norm is the sum of the
individual squared norms. Since $t(v)\le 36b(v)/(6R+1)$ on both sides,

$$
  |C|^2 \le \sum_{x\in C}\prod_i t(x_i)
  \le \left(36\frac{6R}{6R+1}\right)^l.
$$

[Bound.lean](Bound.lean) checks this for arbitrary codes, including
ones that use different summands in a given position. The gap is
strict for the fixed finite graph. Its size is very small, and the
construction does not optimize the graph order.
