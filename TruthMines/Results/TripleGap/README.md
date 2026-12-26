# More items for pairs than for triples

A binary count test reports how many of the chosen items belong to a specified
pool. An order-$h$ design distinguishes every two different $h$-element subsets
of the items from the vector of $n$ counts. Write $M_h(n)$ for the largest
number of items in such a design.

[Solution.lean](Solution.lean) proves `strict_gap` (specified in [Statement.lean](Statement.lean)), showing that for all sufficiently large $n$,

$$
2^{0.00048 n} M_3(n) \le 2^{\lfloor n/2\rfloor} \le M_2(n).
$$

More precisely, `triple_rate` in [Solution.lean](Solution.lean) gives $M_3(n)\le 2^{0.49950921 n}$
eventually. Both results quantify directly over matrices satisfying
[Tests](../../Core/InformationTheory/SubsetSumPacking.lean). The bound applies in particular to binary
$B_3$ codes, where even multisets must have distinct sums.
[Field.lean](Field.lean) checks the pair construction in characteristic two.
The two blocks of bits represent $x$ and $x^3$ over a binary field. For
$x\ne y$, their two field sums give $x+y\ne 0$ and determine $xy$, hence
the unordered pair. An extra zero row handles odd lengths.

[D’yachkov, Section 5.1.1](https://arxiv.org/pdf/1401.7505#page=45)
asks for better upper bounds for designs. Equation (7) for the more restrictive
multiset problem gives about 0.56260 bits for triples. See also
[Fan, Gu, Hachimori and Miao, Lemma 3.4](https://arxiv.org/pdf/1905.10180#page=8).
The [odd-order bound](../OddSums/README.md) gives 0.50877991, still above
the classical half-rate construction for pairs of
[Lindström](https://doi.org/10.1016/S0021-9800(69)80038-4).
The new argument separates the two exponential rates. Their exact values
remain open.

## A weighted count of quadruples

Split the tests into a prefix of length $a$ and suffix of length $b$.
For an ordered quadruple of items write $d_i$ for the sum of the first
two bits minus the sum of the last two in row $i$. Allow repeated items.
Keep the quadruples with $d_i=0$ on the prefix. Give each a weight $w$
equal to the product over the suffix of

$$
K(0)=1,\qquad K(\pm1)=r=1/\sqrt{2},\qquad K(\pm2)=0.
$$

Let $Q$ be the sum of the weights and $M$ the number of items.
Draw independent phases, uniform fifth roots of unity on the prefix and
uniform from $\{e^{i\pi/4},e^{-i\pi/4}\}$ on the suffix.
Let $F$ sum, over items, the product of phases in rows containing that item.
Expansion gives $Q=\mathbb E|F|^4$. On the suffix this uses the first two
moments $r,0$ of a single phase. Complementing the entries of any row
preserves $Q$. Average over all choices of row complements before taking
the fourth power and use convexity. This gives
([Moment](Moment.lean), [Lower](Lower.lean))

$$
Q\ge M^4 (3/8)^a \gamma^b,\qquad \gamma=(3+4r)/8.
$$

## How often can an extreme triple occur?

Fix a suffix row. Multiply the summands of $F$ with bit one in this row
by $-1$. Switching between the two phases rotates just those summands
by a quarter turn. The key [comparison](Quadrature.lean) is

$$
(3-4r)(|u+v|^4+|u+iv|^4)
\le (3+4r)(|u-v|^4+|u-iv|^4).
$$

Indeed the squared norms are $h\pm x,h\pm y$ where
$h=|u|^2+|v|^2$ and $x^2+y^2\le h^2$. Writing $z=r(x+y)$, we have
$z\le h$ and $3hz\le 2h^2+z^2\le 2h^2+x^2+y^2$.
Average the comparison over all phases. The modified fourth moment
sums the weights with sign $(-1)^{d_i}$. It follows that the weight with
$|d_i|=1$ is at most $4\beta Q$, where $\beta=r/(3+4r)$.

Complement the bits in the last two slots. Their four-bit total is now
$2+d_i$. Among the four ways to omit one slot there is exactly one that
leaves three equal bits if $|d_i|=1$, and none for $d_i=0$.
The remaining cases have zero weight. Summing over rows, some fixed
slot $j$ has $\sum w c\le b\beta Q$ where $c$ counts suffix rows
with three equal remaining bits
([Switch](Switch.lean), [Omission](Omission.lean)).

## Counting records

Record the item in slot $j$ and the suffix vector of remaining bit counts.
On quadruples with distinct entries this record has multiplicity at most
$4^4$, by [colored packing](../../Core/InformationTheory/SubsetSumPacking.lean).
To see this, fix a coloring of items into the four slots and restrict to
quadruples respecting the coloring. Two quadruples giving the same record
have the same full signed sums. Cross the positive slots of one with the
negative slots of the other. The two crossed sets have the same test counts
and each contains the common omitted item. Cancel it and use the triple
design property. Colors then recover each slot. A random coloring respects
any given distinct quadruple with probability $4^{-4}$.

For either omitted transformed bit $e$, the four possible remaining
counts $k$ have total price

$$
\sum_{k=0}^3 K(k+e-2)\,3^{-\mathbf{1}_{k\in\{0,3\}}}=L=1+4r/3.
$$

The quantity $w(1+\ln(3)(b\beta-c))$ sums to at least $Q$. On distinct
quadruples bound it by $w3^{b\beta-c}$ and apply the price sum independently
in each row. On repeated quadruples use $Dw$ with $D=1+b\beta\ln 3$.
Their total weight $B$ satisfies $dB\le Q+(16dM)^2$ for all $d\ge0$.
Indeed fixing two slots to the same item leaves a phase sum bounded in
modulus by $|F|^2$. Sum over slots and items and use
$16dM|F|^2\le |F|^4+(16dM)^2$.
Taking $d=2D$ yields
([Budget](Budget.lean), [Repeats](Repeats.lean), [Upper](Upper.lean))

$$
Q\le 2\cdot 4^4 M e^{bS}+(32DM)^2,\qquad S=\ln L+\beta\ln 3.
$$

Since $L=(8/3)\gamma$, either $M<e^{bS}$ or
$M^2\le (8/3)^n L^{-b}(2\cdot4^4+(32D)^2)$.
Choose $b=\lfloor 0.43419261 n\rfloor$ to balance the exponents.
[Numbers](Numbers.lean) and [Converse](Converse.lean) check the logarithms
and rounding. A strict margin in the exponent absorbs the polynomial factor.
