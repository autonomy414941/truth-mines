# Sharp cyclic additive bases of order three

[Solution.lean](Solution.lean) proves `TruthMines.Results.CyclicTripleBasis.sharp_triple_degree`.
For every $\varepsilon>0$, **every sufficiently large integer $d$** admits
an integer $n>0$ and a set $A\subseteq\mathbb Z/n\mathbb Z$ such that

$$
 |A|\le d,\qquad A+A+A=\mathbb Z/n\mathbb Z,\qquad
 d^3\le(6+\varepsilon)n.
$$

[Statement.lean](Statement.lean) spells out coverage using three summands, with
repetition allowed. The modulus can depend on the budget. The corollary
`sharp_triple_basis` gives arbitrarily large $n$ with $|A|^3\le(6+\varepsilon)n$.
The construction gives no threshold of practical size and no assertion
for every prescribed modulus.

## Why this constant

The counting bound for $d$ elements is $\binom{d+2}{3}$ unordered triples
with repetition. See also [`CirculantBases.HasBasis.counting`](../CirculantBases/FactorialBound.lean)
with $k=3,b=1$, taking the three witnesses in `IsTripleBasis` as the values
of the representing function on `Fin 3`.

Thus the largest possible order of a cyclic group at this budget is
$(1/6+o(1))d^3$. The same leading constant holds for the maximum order
of a directed circulant of outdegree at most $d$ and diameter at most three.
Indeed, use the nonzero elements of $A$ as jumps, omitting zero summands.
Conversely add zero to a jump set to pad paths of length at most three,
giving the upper bound $\binom{d+3}{3}$. These graph interpretations are
elementary consequences of the formal sumset statement.

[Bevan, Erskine and Lewis, Theorem 10(b)](https://arxiv.org/pdf/1506.04962#page=9)
give the directed lower coefficient $9/125$.
[`Cslib.CyclicBasis.exists_triple_basis`](https://github.com/cslib-community/cslib-frontier/blob/f94cbdcf742ad773666384ac98f30f0ee19763e7/CslibFrontier/Foundations/Combinatorics/Additive/CyclicBasisBounds.lean#L153)
gives $5/54$ for the same three-summand model and every sufficiently large
budget. [Madrigal](https://doi.org/10.5281/zenodo.25319955) and
[CirculantBases](../CirculantBases/README.md) address the exponential rate
as the number of summands tends to infinity.

## Construction

The [two-summand discussion for Green 33](https://github.com/1337isnot1337/solved-conjectures/issues/1556)
and its [quasi-Sidon construction](https://github.com/1337isnot1337/solved-conjectures/tree/a86ffb2afdd3490c3ea73829e9b96f75854173a8/research/erdos-819-quasi-sidon/sharp)
motivate the use of sparse differences, random translations and an exact
lift with competing representations assigned to slots. For three summands
one must control the concurrence of three *pairs* of partners. We give
the argument below with pointers to the formalization.

### A cyclic quotient with many representations

Fix $t\ge3$ labels and put $g=\binom t3$. A block consists of a cyclic
group of order $Q$ and maps $A_i:U\to\mathbb Z/Q\mathbb Z$, one per label,
with $|U|^3\le Q$. Write $A_i$ also for the image. For arbitrarily small
$\delta>0$ and arbitrarily large $|U|$, we want the following.

* Every three distinct labels give at least $(1-\delta)Q$ sums.
* For $i,j$ distinct from $w$, allowing $i=j$, the support
  $A_i-A_j+A_w-A_w$ has size at most $\delta Q$.
* For three mutually disjoint pairs of labels, write $s_1,s_2,s_3$ for
  sums of the corresponding pairs. The possible $(s_1-s_3,s_2-s_3)$
  occupy at most $\delta Q^2$ points.

[Simultaneous.lean](Simultaneous.lean) reduces this to one sparsity
condition per block. Stack residues using $x+Qy$, taking the standard
representative of the lower residue. Choose one input triple for each
attained lower sum. Then higher sums translate by a fixed carry, so the
coverage fractions multiply. A lower sparse support stays sparse. For an
upper one we can keep the exact signed lower sum in an interval of length
$4Q$ per component, losing a factor at most 16. There are finitely many
tests for fixed $t$.

[Window.lean](Window.lean) supplies the common linear decoder. The row
moduli are close to $P$ and congruent to it modulo the determinant of
the integer matrix $W$. An exceptional row may drop this congruence if
the corresponding column of $W^{-1}$ is integral. Given a collision
$Wx=\Lambda k$ with diagonal modulus matrix $\Lambda$, the adjugate
identity and coprimality with $P$ show that $z=W^{-1}k$ is integral.
Now $x=Pz+W^{-1}(\Lambda-PI)Wz$. A maximum coordinate of $z$ rules out
a nonzero collision in a slightly shortened box. [Primes.lean](Primes.lean)
uses Chebyshev's bound and pigeonholing to find the required clusters
of primes without specifying the residue class in advance.

For $i=j$, linear directions in dimension three reduce the signed
support to two short integer differences. For disjoint pairs, choose
directions $(1,a,b)$ with equal $a$ within each pair and every three
directions independent. A perturbation of $b=a^2$ achieves this
([Planes.lean](Planes.lean)). The first two coordinates of each pair
depend on just one integer sum. Together with two last-coordinate
differences this gives five parameters in place of six
([LinearImages.lean](LinearImages.lean)).

### The nonlinear block

For distinct $x,y,w$ take $m$ main digits and a fixed number $k$ of
starters, including one for each ordinary pair. In cyclic order each
label has one input per digit. The three rows per digit are a first row,
an auxiliary row and a high row. The high moduli are distinct nearby
primes $p_j$. First rows in the main run have radices $p_j-1$ and are
packed into one integer. All other rows have their own distinct nearby
prime moduli. [Encoding.lean](Encoding.lean) implements the following maps.

* Special labels $x,y$ use $(u,0,g_j^u)$ and its negative in the main
  run, with $g_j$ primitive modulo $p_j$. At a starter use $(u,0,u)$
  and $(u,0,2u)$.
* An ordinary input contributes $(cu,au,bu)$, with the last contribution
  delayed into the **next** high row. At main digits $w$ has column
  $(0,1,0)$. [Directions.lean](Directions.lean) builds the remaining
  columns by adjoining the first unit vector and shearing by multiples
  of all determinants. Every ordinary pair is independent in the first
  two rows, every ordinary triple is independent, and the required
  inverse columns are integral. At a starter for $i,j$ use
  $(1,a,(a-a_i)(a-a_j))$ with distinct positive $a$.

[Ordinary.lean](Ordinary.lean) decodes three ordinary labels using the
first two rows and the next high row. For two ordinary labels, the high
row after their starter contains only the special contribution. Recover
that input, then the ordinary pair, and continue around the cycle.
The main digits are always visited in carry order. With both special
labels present, [Special.lean](Special.lean) recovers the ordinary input
from the auxiliary row. The difference of exponents and the difference
of powers recover both special inputs when unequal. Excluding coincident
digits costs a vanishing fraction as the digit length grows.

In the desired signed difference the two special inputs are now
interchangeable independently at every main digit. The quiet label
$w$ contributes there only in the auxiliary row. In a starter it costs
one signed input difference. [Savings.lean](Savings.lean) bounds the
fraction by $(4/5)^m 2^k$, arbitrarily small for fixed $k$.

### Selecting edges

A vertex is a label and an input. Translate each label independently,
and mark every triple of differently labelled vertices by its sum.
For each fixed raw input triple count the following unwanted incidences.

1. An edge of another label triple at the same mark shares a vertex.
   A uniform difference of shifts must lie in a translate of at most
   $|U|^2$ pair sums.
2. At some mark two different label triples cover the vertices, one
   covering two and one covering the third. The required signed sum
   $A_i+A_j-A_k$ lies in a translate of a tested four-term support.
3. Three different label triples supply one witness each. Intersecting
   partner pairs give the four-term support directly. Disjoint pairs
   require a pair of shift differences in the tested joint support.

For any three different triples the two shift differences are jointly
uniform. A label in the first but outside the second agrees with exactly
one of them in its membership in the third. It can correct one coordinate
while fixing the other ([Triples.lean](Triples.lean)). This also handles
labels shared with the original edge. [Clean.lean](Clean.lean) bounds the
discarded fraction by $g(1+\#\mathrm{Violation})\delta$ with the finite
index set in [Forbidden.lean](Forbidden.lean). Select one representation
per label triple at every remaining mark. By [Design.lean](Design.lean)
they form a matching and the only good mark incident to all three
vertices of any selected edge is its own.

### Lifting to full coverage

Use three rows per mark and one global row, so $d_0=3Q+1$.
For arbitrarily large $L$ in a fixed arithmetic progression use row
moduli $gL^3+1+Dj$ for $0\le j<d_0$, with $D$ divisible by $Q$, $d_0!$
and all relevant determinants, and $D\mid L$. These moduli are pairwise
coprime and coprime to $Q$. Write $M$ for their product and
$X=g^Q(L+1)^{d_0}$.

Give each vertex a distinct integer identifier $x$ in $(a,2a]$. At
each mark it has one variable of width $g(L+1)^3$ and column $(x^2,1,x)$.
Replace $x^2$ by zero if the vertex is incident to this mark. For any
selected edge at $s$, all blocks at other marks are invertible. With
one zero this uses $x(y+z)>yz$, and with two zeros it uses distinctness.
At $s$ the first row is reserved for its $g$ slots. One scalar per vertex
in $[0,L]$ fills a slot of length $(L+1)^3$ in radix $L+1$. The global
row adds the original square contributions over all marks. Subtract the
known contributions of the other blocks to complete the block at $s$.
[LiftMatrix.lean](LiftMatrix.lean) and [Shorten.lean](Shorten.lean)
give exact coverage using bounded integral corrections to carries.
The cost is at most $X$ points per vertex.

For $h$ discarded marks, $M\le gX^3$. If $h>0$ choose $r$ with
$hg\le r^3\le8hg$. Two shared digits of width $rX$ and a third of width
$\lfloor gX/r^2\rfloor+1$ per discarded mark cost at most $4rX$ points
for $L\ge Q$. Choose $h/Q\le1/(512g)$, so $(4r)^3\le Q$.
[Repair.lean](Repair.lean) and [LiftBound.lean](LiftBound.lean) give

$$
 n\ge Q(gL^3)^{d_0},\qquad |A|^3\le(t+1)^3 QX^3.
$$

[Core power-scale counting](../../Core/Combinatorics/PowerScaleCounting.lean) fits any sufficiently large budget between
consecutive size bounds. Their ratio tends to one for fixed $t,Q$.
Finally $(t+1)^3/\binom t3$ tends to six.
