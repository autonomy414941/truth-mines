# The eventual exact maximum in Green's problem 24

Let $M(n)$ be the largest number of pairs $(x,d)$ with $d\ne0$ and
$x,x+d,x+3d\in A$ among all $n$-element sets $A\subset\mathbb Z$.
Both signs of $d$ count. We prove

$$
M(n)=\left\lfloor n^2/3\right\rfloor+1-n
\qquad (n\ge 10^{84}).
$$

The estimates used in this proof give, for every $n$,
$0\le 3(M(n)+n)-n^2\le 2\cdot 10^{56}$.
The numerical thresholds were chosen for ease of verification.
The full set of exceptional sizes remains open. For example, the
[known seven points](https://maths.wustep.me/problems/affine-013/)
$\{0,3,6,8,9,12,18\}$ give 11
copies, whereas the eventual formula gives 10.

[Statement.lean](Statement.lean) states `Claim.eventual_exact` and `Claim.bounded_remainder`, and [Solution.lean](Solution.lean) proves `eventual_exact` and `bounded_remainder` (via [Main.lean](Main.lean)) in
`TruthMines.Results.AffineTriples`. The definition of `extremal` in [Statement.lean](Statement.lean)
expands to the supremum in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/24.lean).
[Extremal.lean](Extremal.lean) proves attainment and removes the diagonal.
There are no restrictions on the diameter, density, residue distribution
or number of components of $A$.

## Context and sources

[Green, problem 24](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=15)
asks for the maximum. [Aaronson](https://arxiv.org/abs/1801.07135) conjectured
the leading coefficient $1/3$. The asymptotic result was already proved by
[JenW1N](https://conjectures.io/results/4b04c9b9-323d-446c-84e1-65f9dd09231d)
and independently in
[Affine copies of {0, 1, 3} in sets of integers](https://doi.org/10.5281/zenodo.25136342)
by 102 GPT-6.3 Astra agents. The latter proves a cyclic area inequality
and uses a variational principle to obtain the asymptotic result.

[Public research notes](https://github.com/wustep/maths/tree/main/problems/affine-013)
record the seven-point example and the construction that improves on an
interval when $3\mid n$. Iansen proved the eventual formula for a bounded
number of intervals [in a first paper](https://doi.org/10.5281/zenodo.25085529)
and then [for at most $r$ intervals when $n\ge Cr$](https://doi.org/10.5281/zenodo.25184177),
for an absolute $C$. See also [Yu's conditional bound](https://doi.org/10.5281/zenodo.24741042)
and [Iansen's work on stability and finite deficits](https://doi.org/10.5281/zenodo.25290527),
especially Theorem 7 on the loss from a large residue class and Theorem 15
and Corollary 16 on peeling the same number of chains in six rectangles.
The latter estimates give a small remainder under a coverage hypothesis.
Here a quantitative shifted inequality supplies the required coverage
whenever the alternative loss estimates do not already suffice.

## Proof

Write $T(A)$ for the number of triples $2x+z=3y$ in $A^3$, including the
diagonal, and $D(A)=|A|^2-3T(A)$. The upper bound amounts to $-D(A)\le3$.
We first prove a uniform, much larger bound on $-D$. We then use that
bound to resolve integer rounding at large sizes.

### How the three residue classes share the error

For finite sets $X,Y$ of sizes $W,Z$ let $C_j(X,Y)$ be three times the
number of triples with first and last endpoints in $X$, middle in $Y$,
and $2x+z=3y+j$. Use the following functions from [Defect.lean](Defect.lean).

$$
B(W,Z)=W^2-(W-Z)_+^2,\qquad
E_j(X,Y)=C_j(X,Y)-B(W,Z)-D(X)/2 .
$$

Write $m(X)$ for the number of ordered pairs of endpoints that agree
modulo three but have their intermediate point outside $X$.
For $3\nmid j$, the shifted endpoints lie in consecutive classes in
one of the two cyclic orders. Each unordered pair of different classes
occurs once. Counting all these potential pairs yields

$$
E_j(X,Y)\le (W-Z)_+^2-\tfrac32 m(X).
$$

In fact the difference between the two sides is three times the number
of lost shifted pairs. This already controls the direction $W\le Z$.

Put $A_i=\{a:i+3a\in A\}$ for $i=0,1,2$. On restricting the middle to
class $k$ and both endpoints to class $i$, the new shift is $k-i$.
Since $B(W,Z)+B(Z,W)=2WZ$, the diagonal terms cancel exactly with
the six half-deficits. [Thirds.lean](Thirds.lean) gives

$$
-D(A)=\sum_{i\ne k}E_{k-i}(A_i,A_k).
$$

### From ordered chains to quantitative scalar estimates

For three sets of cardinalities $a,b,c$, remove the row of the least first
endpoint and the column of the greatest last endpoint. On that boundary
the sum $2x+z$ is injective. After $k\le\min(a,c)$ such removals the count
is at most $kb+(a-k)(c-k)$. Optimizing over integer $k$ bounds it by
$\Phi(a,b,c)+1/4$, where

$$
\Phi(a,b,c)=ac-\tfrac14\big((a+c-b)_+^2-(|a-c|-b)_+^2\big).
$$

[Chain.lean](Chain.lean) proves this directly for finite integer sets.
The additive $1/4$ per rectangle makes the homogeneous cyclic estimates
insufficient on their own.

We may now assume $W>Z>0$ and $3\nmid j$. Replace $Y$ by $Y-j$ so
the shift becomes $4j$. The middle and last points now have the same
parity. If $X$ lies in one parity $q$, discard the other parity from
the translated middle set. Apply $u\mapsto (u-q)/2$ to the retained
points in both sets and divide the shift by two. This preserves $W$,
$D(X)$ and the shifted count. The middle size can only decrease, so
the new excess bounds the original from above. The endpoint diameter
strictly decreases since $W\ge2$. The full transfer, including the
allowance depending on $Z$, is in [Halves.lean](Halves.lean). If no
middle points remain, the shifted count is zero. Otherwise repeat the
normalization as needed.

For the following comparisons **both endpoint parities are populated**.
Write $0<x\le y$ for the two parity masses of $X$,
$a,b$ for their triples of masses modulo three, and
$D_1,D_2$ for the deficits on those parities. The signed quantity

$$
G=xy-\tfrac32 a\cdot b-\tfrac34 x^2
$$

satisfies $D(X)\ge D_1+D_2+2G$. For the mixed terms in one direction
count endpoint pairs agreeing modulo three. For the other, the middle
and last points occupy opposite residues modulo four within the smaller
parity, giving at most $x^2/2$ pairs. See [ParityGap.lean](ParityGap.lean).

The scalar comparisons strengthen Lemmas 4.1 and 4.2 of the cyclic proof.
Here $W=x+y>Z>0$, and $h=2(W-Z)/3$ is the common price of a middle point.

* For $h\le x$, pool the three trits in each parity via supporting linear
  forms in the pair products. The completed squares in [Low.lean](Low.lean)
  leave $h^2/1000$ in reserve. Thus
  $C_{4j}\le B(W,Z)+G_+-h^2/1000+9/2$.
* For $h\ge x$, let $z$ count middle points in the larger parity.
  The other parity costs at most $3x(Z-z)$. Among the remaining terms
  write $R,I$ for the scaled counts with first endpoint in the smaller
  and larger parity, respectively. Split the middle and last classes once
  more modulo four. [Mixed.lean](Mixed.lean) gives either
  $R\le 2xz+G-xz/10^6+9/2$ or
  $R+I\le B(W,z)+G_+-z^2/10^6+9$.
  If $G\le xW/10^6$, we can instead use
  $R+I\le B(W,z)-Wz/500000+9/4$.
  The last estimate comes from shifting the center of the clipped
  quadratic in [GateDefs.lean](GateDefs.lean) and proving quantitative
  endpoint bounds in [GateTri.lean](GateTri.lean). The interior comparison
  charges an additional $xz/10^6$ to the mixed score and subtracts
  $z^2/10^6$ from the internal allowance. These perturbations preserve
  the two-coordinate convexity and fit the slack at the single-coordinate
  vertex in [HighSingle.lean](HighSingle.lean).

### Why rounding remains bounded

[Induction.lean](Induction.lean) uses cardinality and then diameter.
A single occupied residue class can be divided out. Each genuine split
reduces the cardinality. The unshifted estimate comes first at each step,
followed by all shifts prime to three, for all middle sets.

With $L=10^{56}$ and $K=10^{25}$, the simultaneous assertions are

* $-D(X)/2\le L$, and also at most $100W-25$ for a nonempty set,
* $E_j\le100W$, and either $E_j\le K$ or
  $E_j+WZ/10^{14}\le\min(100W,L)$.

The linear allowance absorbs the per-rectangle errors. In the high-price
case use the larger parity's shifted estimate for $I$ when using the
bound on $R$ alone. The reserved terms pay for recursion and for the
middle points in the smaller parity. [Decay.lean](Decay.lean) and
[HighStep.lean](HighStep.lean) carry out these comparisons.

At low price, a positive excess requires $(W-Z)^2\le10^6 W$ and
$m(X)\le10^6 W$. The deficit bound then forces the three trit sizes
close to $W/3$. If the smaller parity has mass below $0.36W$, the
signed gap forces that mass to be bounded, hence also $W-Z$.
Otherwise all six cells have size at least $W/100$ for large $W$.
Indeed a small cell would leave the complementary parity too large
in that trit, forcing many missing pairs by a chain bound.
A common price $(W-Z)/4$ in the six rectangles now gives

$$
E_j\le 9/2-(W-Z)^2/8-3m(X)/2 .
$$

To close the three-class recursion, a large excess can only occur with
a small partner. An empty partner costs $-D(X)/2$ exactly. The elementary
estimate $-D(X)/2\le 2(m(X)+2)^2$ from [Doubling.lean](Doubling.lean)
ensures that any class using nearly its entire allowance gives back
enough through the opposite direction. [PaidPair.lean](PaidPair.lean)
and [PaidTriple.lean](PaidTriple.lean) give the accounting for all three pairs.

### Resolving the last unit

Run the estimates again with $W\ge10^{80}$ and $Z>0$. Use the endpoint
bound for $W\le Z$. For $W>Z$ first apply the parity reduction above
as in [SharpShift.lean](SharpShift.lean). If this removes the entire
middle set, the original count vanishes, and $B(W,Z)\ge W$ together
with $-D(X)/2\le L$ gives $E_j\le-10^{60}$. Otherwise the following
estimates concern the reduced sets, with $0<x\le y$ and $W>Z>0$.
At high price the strict margins then give $E_j\le-10^{60}$.
At low price an excess above that level still forces nearly uniform trits.
A nonempty scarce parity is now impossible because its gap would exceed
the absolute deficit allowances. The six cells are therefore populated.

Write $r=W-Z\ge0$. If $r\le1$, use the endpoint bound. For $3\le r\le6$,
one chain per cell loses at least $3r-6$ shifted pairs, and
$r^2-3(3r-6)\le0$. For $r\ge6$, use the common real price above.

Suppose $r=2$ and no shifted pair is lost. For successive trits $A,B$,
one chain for each last parity forces at least $2|A|+|B|-Z-2$ losses.
The three lower bounds sum to zero. Hence each is attained, and each
trit block has to reach the least middle point, since otherwise we
could delete it and increase that lower bound by one. All endpoint pairs
are available, so $2\min A+\min B=3\min Y+j$ in every block. The three
cyclic equations force equal minima in distinct trits. This contradiction
supplies the missing unit of loss. See [Minima.lean](Minima.lean).

Thus, apart from the large negative alternative, $W\le2Z$ and
$E_j\le1-3m(U)/2$ for a possibly rescaled endpoint set $U$ of the same
size and deficit. When all three trits of an integer set are large, each
unordered interaction is at most one. For a set $U$ of size at least
$10^{82}$ this also gives $-D(U)/2-3m(U)/2\le1$. Indeed, if $m(U)$ is
large the absolute allowance suffices, and otherwise all its trits are
large and the left side is an integer at most $3/2$.

Finally take $n\ge10^{84}$. Divide out any common power of three after
translation. If the second largest trit is very small, the large negative
alternative dominates both other interactions. Otherwise the two largest
trits have size at least $10^{82}$. A nonempty third trit gives three
bounds of one. With an empty third trit, use the preceding integer estimate
on each of the two other trits and the bound of one for their interaction.
[SharpTriple.lean](SharpTriple.lean) concludes $-D(A)\le3$.

An interval attains the claimed count when $3\nmid n$. When $3\mid n$,
take $\{0,\ldots,n-2,n\}$. Relative to the interval, there are two extra
congruent endpoint pairs and just one lost pair $(n,n-3)$.
[Construction.lean](Construction.lean) proves the matching lower bound.

## Reuse and verification

The files with an Apache header adapt the scalar Lean code in
[green24.zip](https://zenodo.org/api/records/25136342/files/green24.zip/content).
[NOTICE](NOTICE) and [LICENSE-Apache-2.0](LICENSE-Apache-2.0) identify the
source and license. These files include the kernel, supporting forms,
modified scalar statements, and their proofs. No cyclic transfer theorem
or external result is assumed. The integer recurrence, loss estimates,
rounding argument and endpoint constructions are proved here.

To build the entry points, run `lake build TruthMines.Results.AffineTriples.Solution`.
They use only `propext`, `Classical.choice` and `Quot.sound`.
