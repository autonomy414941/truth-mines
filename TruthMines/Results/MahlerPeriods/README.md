# Digit complexity, Mahler values and curve periods

The Results entry points in `TruthMines.Results.MahlerPeriods` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Write $E=\overline{\mathbb Q}$ and let $P$ be the field generated over
$E$ by iterated integrals of regular differentials on smooth affine
curves over $E$, along piecewise smooth paths with algebraic endpoints.
The [definition](../../Core/NumberTheory/Transcendence/Curves/PeriodDefs.lean)
uses nested interval integrals. In particular $P$ contains $\pi$ and all
logarithms of nonzero algebraic numbers.

## Digit complexity

Let $p_b(x,n)$ count the distinct length-$n$ blocks anywhere in
the base-$b$ fractional digits of $x$. We use the expansion given
by successive [floors](DigitBlocks.lean), with indices starting at zero.
For every irrational real $x$ algebraic over $P$ and every integer $b\ge2$,

$$
\lim_{n\to\infty}\frac{p_b(x,n)}{n}=+\infty.
$$

In particular every irrational real with automatic digits is
**transcendental over $P$**. See [ComplexityGrowth.lean](ComplexityGrowth.lean).
The [finite-kernel proof](AutomaticWords.lean) works in any input
base $q\ge 2$, even when $q\ne b$. If the $q$-kernel has size $D$,
then an aligned block of length $q^k$ is determined by $D$ digits.
A factor of length $n$ meets at most two such blocks for the first
$q^k>n$, giving $p_b(x,n)\le q b^{2D}n$.

[Adamczewski and Bugeaud](https://annals.math.princeton.edu/2007/165-2/p04)
proved superlinear growth for irrational algebraic numbers.
[Yu, Theorem 1.3](https://arxiv.org/pdf/2612.11441#page=3) gives a
lower bound of two on the limsup for $\pi$.
[Krisman, page 3](https://hexagonmath.org/pdf/2612.01588v1#page=3)
points out that a repetition argument with the curve-period subspace
theorem excludes membership in $P$ for irrational automatic numbers
and leaves transcendence over $P$ open.

Here is the distinction between the two steps of the proof.

* For irrational $x\in P$, [repetitions](Repetitions.lean) of length
  $n$ cannot begin twice in the first $Cn$ positions for any fixed $C$
  and all sufficiently large $n$. After separating overlaps, apply
  the subspace theorem to $b^j,b^i,\lfloor b^j x\rfloor-\lfloor b^i x\rfloor$
  and use the finite places dividing $b$. Equal blocks make the form
  with coefficients $x,-x,-1$ small. The gap between the positions
  tends to infinity, so a fixed rational relation contradicts irrationality.
* For $x$ algebraic over $P$, a linear bound along a subsequence
  would put $x$ in an [approximation field](LinearComplexity.lean)
  linearly disjoint from $P$ over $E$. Hence $x\in E\subset P$,
  contradicting the first step. We need the bound only at lengths
  $4n$ along one free ultrafilter. Monotonicity passes from an
  arbitrary sequence of lengths to their roundings down to multiples
  of four.

### From bounded word counts to a fixed list of rational coordinates

Assume $p_b(x,4n)\le Kn$. At some $2n\le m\le4n$ at most $K$
length-$m$ words have two or more right extensions, by summing
[successive increases of complexity](WordCount.lean). Mark occurrences
of these words, the initial word, and one recurrent word. Each gap
between consecutive marks is [forced](ForcedPaths.lean) by its
initial word and the next digit. No interior word can repeat, so
the gap has length at most $Kn+1$.

From a marked position, go to the first mark at least $n$ steps
ahead. Before its final gap this step has a short part of length
less than $n$. For fixed initial and terminal marks of this short
part, take the shortest such transition. All longer ones have this
prefix. Their extra parts are prefixes of the same word and
[commute under concatenation](Overlaps.lean) by overlap. Thus all
nonempty extra parts, repeated periodically, have the same value.
[Two rationals](ShortTransitions.lean) suffice for the short part,
with variable powers of $b^{-1}$ for their positions.

The [tables](CompressedSteps.lean) have at most
$2(K+2)^2+b(K+2)$ entries of at most $(K+1)n$ digits each in the
numerator and denominator. Reading $J$ [steps](ReadSteps.lean)
costs no new table entries and leaves error at most $b^{-Jn}$.
The variable positions are handled by the dimension argument below.

### Distance to arbitrary finite words

Fix $K\ge 1$. For a word $v$ of length $N$ in the base-$b$ alphabet,
write $p_v(m)$ for the number of distinct factors of length $m$
**contained in the word**. Let $H_N(x,v)$ count the discrepancies
with the first $N$ fractional digits of $x$. For every irrational
real $x$ algebraic over $P$, [PrefixErrors.lean](PrefixErrors.lean) gives

$$
\lim_{N\to\infty}
\min_{v:\,p_v(m)\le Km\ (1\le m\le N)}
\frac{H_N(x,v)}{\log N}=+\infty.
$$

The minimizer may change with $N$. For example, this works uniformly
against prefixes of all automatic words with given input base and
bounded kernel size. For $\pi$, [Yu, Corollary 1.5](https://arxiv.org/pdf/2612.11441#page=4)
treats sequences with at most two aligned blocks at each scale $k^j$.
Their length-$m$ factors number at most $4km$ by taking the smallest
$k^j\ge m$ and recording the offset in a pair of aligned blocks.

Here is how to handle $R\log N$ changes even if the errors concentrate
in a small part of the word.

1. Append zeros [after the prefix](FiniteWords.lean). This adds at most
   $m$ factors of length $m$. Let $G(t)$ count errors before $t$.
   [Maximizing](DyadicWindows.lean) $G(2^s)-8(R+1)s$ over a suitable
   interval ending at $\lfloor\log_2 N\rfloor$ produces arbitrarily
   large $n=2^s$ for which $[n,2^j n)$ contains at most $8(R+1)j$
   errors simultaneously for $2^j\le n$.
2. Keep the true prefix of length $n$ as a single coordinate.
   [Read the comparison word](ErrorApproximation.lean) from position $n$
   using the fixed tables. Each change contributes a digit difference
   times a shift. At any fixed precision only a bounded number of
   changes are needed. This puts $x$ in the approximation field.
3. Disjointness would give $x\in E\subset P$. But all length-$n$
   blocks of $x$ starting in $[n,(2^j-1)n)$ are then distinct for
   fixed $j$ and large $n$. Each change affects at most $n$ blocks.
   [Counting the surviving blocks](BlockLoss.lean) gives a contradiction
   when $2^j-2>K+1+8(R+1)j$.

## Linear disjointness

The [joint theorem](Subseries.lean) gives $L$ linearly disjoint
from $P$ over $E$, where $L$ is generated over $E$ by all three classes
together.

* All Mahler values as specified below.
* All subseries of $\sum_{n\ge0}a^{q^n}$ for $a\in E$ with
  $|a|<1$ and any integer $q\ge2$.
* All real numbers $x$ for which, in some integer base $b\ge2$,
  every sufficiently long prefix of length $N$ is within $R\log N$
  changes of a length-$N$ word with $p_v(m)\le Km$ at all lengths.
  The constants $K,R$ may depend on $x$. This includes every number
  with $p_b(x,n)=O(n)$.

For the third class, take any finite family of generators and apply the
[window argument](CommonWindows.lean) to the **sum** of their error
counts. This gives one sampling filter for the whole family, even
in different bases. The other two classes work with any filter.
Since each relation involves only finitely many generators, this
[proves disjointness](LogErrorsField.lean) for the full field.

Let $M$ be the field generated over $E$ by **all Mahler values**.
Then $M$ and $P$ are linearly disjoint over $E$. In particular
$M\cap P=E$, and every family in $M$ algebraically independent
over $E$ stays so over $P$. The statements are in
[MahlerField.lean](MahlerField.lean).

A [Mahler function](Scalar.lean) for an integer $q\ge 2$ is analytic
at zero with Taylor coefficients in $E$, meromorphic on the open unit
disk, and satisfies a germ identity

$$
\sum_{j=0}^{m-1} p_j(z) f(z^{q^j}) = 0,\qquad p_j\in E[z],
$$

where at least one $p_j$ is nonzero. Its values are taken at algebraic
points in the open unit disk where $f$ is analytic. One may mix bases
and arguments freely. A coefficient can vanish at the point, and the
orbit can pass through poles of $f$.

The [linear disjointness theorem of Faverjon and Adamczewski, §1.1](https://arxiv.org/pdf/2611.12396#page=3)
separates algebras of Mahler values for inequivalent base and argument
pairs. Here one side can contain all pairs together. The other side
is the field of curve periods. The argument does not require the
classification of relations internal to the Mahler values.

## Arbitrary subseries

Fix integers $q,b\ge 2$. For any pairwise disjoint family of infinite
subsets $A_i\subseteq\mathbb N$, the numbers

$$
x_i=\sum_{n\in A_i} b^{-q^n}
$$

are algebraically independent over $P$. There is no restriction on
how fast the successive elements of $A_i$ grow. In particular the
full series is a [Mahler value transcendental over $P$](Fredholm.lean).
Its analytic realization $F(z)=\sum_{n\ge0}z^{q^n}$ satisfies
$F(z)=z+F(z^q)$ in the open unit disk.

More generally, adjoining to $M$ all subseries $\sum_{n\in A}a^{q^n}$
at **all** algebraic $|a|<1$, for all $q\ge 2$ and all $A$, still gives
a field linearly disjoint from $P$ over $E$. See [Subseries.lean](Subseries.lean).
This last statement allows arbitrary dependencies among the generators.

For context, [Nishioka, Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/82567#page=1)
studies algebraic independence over the algebraic numbers for
Fredholm series in different bases. [Krisman, Theorem 1.4](https://hexagonmath.org/pdf/2612.01588v1#page=3)
covers transcendence over $P$ for individual lacunary expansions
including these singletons. The result here controls mixed relations
even for many subseries in the same base.

The proof has two parts.

* For [approximation](SparseApproximation.lean), use the partial sum
  before index $s(n)$ and the small parameter $t=a^{q^{s(n)}}$ with
  $q^{s(n)}$ comparable to $n$. The partial sums have logarithmic
  height $O(n)$ in a fixed number field. For each fixed $J$ the
  ultrafilter fixes the next $J$ membership decisions, so the next
  block is a fixed polynomial in $t$. The tail is $O(|t|^{q^J})$.
  This puts all these values in the same approximation field as $M$.
* For [independence over $E$](SparseIndependence.lean), expand a
  nonzero integer polynomial in the truncated series. Pick a monomial
  of maximal degree $d$ and widely separated indices $n_j$ from its
  designated sets. The exponent $S=\sum_j q^{n_j}$ is
  [isolated](Isolated.lean) among all sums of at most $d$ powers.
  To see this, reduce modulo $q^{n_j+1}$ for every $j$. Every nearby
  sum must have a summand in each of $d$ disjoint windows. This uses
  all its summands and forces equality up to permutation. Disjointness
  of the sets identifies the monomial. Each exponent has a
  [bounded number of representations](CountPowers.lean) depending only
  on the degree. Consequently one can choose the gap $R$ so large
  that, after multiplication by $b^S$, earlier terms are multiples
  of $b^R$, the central contribution is nonzero of magnitude below
  $b^R$, and the remaining tail has magnitude below $1/2$. This works
  uniformly for all sufficiently long truncations. Passing to the
  limit and applying linear disjointness gives the result over $P$.

## All polynomial relations for a finite alphabet

Fix $q,b\ge 2$. For any family $u_i:\mathbb N\to P$ with each
$u_i$ taking only finitely many values, set

$$
y_i=\sum_{n\ge0} u_i(n)b^{-q^n}.
$$

1. [Independence criterion](DigitRelations.lean). The $y_i$ are
   algebraically independent over $P$ exactly when the $u_i$ are
   linearly independent over $\mathbb C$ modulo finite support.
2. [Relation ideal](DigitIdeal.lean). In $P[X_i]$, the kernel of
   evaluation at $y$ is generated by the following explicit affine
   forms. Choose a finitely supported family $c_i\in P$ and put
   $v(n)=\sum_i c_i u_i(n)$. Whenever $v(n)=0$ for all $n\ge N$,
   include the generator

$$
\sum_i c_i X_i - \sum_{n<N}v(n)b^{-q^n}.
$$

For example, partition $\mathbb N$ into two infinite sets. The
corresponding two subsums are independent over $P$. If we add the
full series as a third variable, the only relation needed is that
it equals the sum of the two subsums. Changing a finite prefix
changes the constant term according to the displayed formula.

For a finite selection of sequences, read the simultaneous columns
$(u_i(n))_i$ as a word on a finite alphabet. The subseries attached
to [recurrent columns](RecurrentColumns.lean) are algebraically
independent over $P$, so their differentials are independent over
$\mathbb C$. The other columns give constants in $P$. This computes
all dependencies of the differentials and hence gives the first
criterion. For coefficients in $P$, each dependence recovers an
[affine relation](AffineRelations.lean) with the indicated constant.

To see why affine relations generate the whole ideal, work modulo
those relations. The assignment $1\mapsto 1$, $y_i\mapsto [X_i]$ is
well-defined and $P$-linear on the span, so extend it linearly to
$\mathbb C$. On any finite selection the $y_i$ are affine combinations
of independent subseries. Substituting their images under the linear
map therefore preserves every polynomial identity among that selection.
See [AffineIdeal.lean](AffineIdeal.lean).

## Logarithms and mixed families

[Logarithms.lean](Logarithms.lean) proves that a family of complex
logarithms of algebraic numbers, linearly independent over $\mathbb Q$,
is algebraically independent over the whole compositum $L$ above. The choice of branches is
arbitrary. In particular

$$
\pi,\quad \log 2,\quad \log 3,\quad \log 5,\quad \log 7,\quad\ldots
$$

are jointly algebraically independent over $L$. More generally, for
a family of logarithms $\ell$ as above and a family $y$ in $L$, the
combined family is algebraically independent over $E$ if and only if
$\ell$ is linearly independent over $\mathbb Q$ and $y$ is algebraically
independent over $E$.

The [logarithm theorem](../../Core/NumberTheory/Transcendence/Proofs/IndependentLogarithms.lean)
from the OpenAI Math library gives algebraic independence over $E$.
These logarithms belong to $P$ by the integral of $dx/x$. Symmetry of
linear disjointness transfers independence of all their monomials to
$L$. For the displayed family, the proof uses the rational independence
of $2\pi i$ and the prime logarithms, then rescales the first coordinate
by a nonzero algebraic number.

## Proof of linear disjointness

1. Sample rational sequences of at most exponential height along a
   free ultrafilter. Filter their $E$-algebra by total degree, allowing
   arbitrary powers of exponentially small linear combinations at
   zero degree cost. Work modulo errors of size $O(\exp(-wn))$ at
   precision $w$.
2. At any requested precision allow finitely many variable shifts
   $b^{-s(n)}$ in finitely many integer bases. For multiplicities from
   zero to $r$, add up the positions in each base and [reduce them
   modulo $2n$](ResidueBoxes.lean). The removed powers of $b^{-2n}$
   cost zero degree. At fixed precision the quotient exponent is
   either fixed on the ultrafilter or so large that the term vanishes.
   All residues have common denominator dividing $\prod_b b^{2n}$,
   regardless of $r$ or the number of shifts.
3. Let $h(D,r)$ be the dimension over $\mathbb Q$ of the rational
   germs of these residues times monomials of partial degrees at most
   $D$. At precision a sufficiently large multiple of $D$, the image
   has dimension at least $h(D,r)/2$ over $P$. Otherwise independent
   small linear forms, after clearing denominators, contradict the
   [curve-period subspace theorem](../../Core/NumberTheory/Transcendence/Proofs/CurvePeriodSubspace.lean).
   The ultrafilter selects one rational exceptional subspace.
4. Suppose a finite $E$-independent family has a $P$-linear dependence
   and admits approximations of bounded filtered degree at every
   precision. Multiplication raises filtered degree by a bounded amount
   and increases the multiplicity cutoff by one. The associated
   [matrix pencil](Pencil.lean) is injective for every nonzero
   parameter over $E$. The Nullstellensatz preserves this property
   over $P$. The purported dependence therefore forces the dimension
   over $E$ to grow by at least $h(D,r)/2$ per step. After $N$ steps
   with $N$ proportional to $D$, truncate the small parameter degree
   and cover the resulting box by a fixed number of translated boxes.
   This bounds the final dimension by a constant times $h(D,r+N)$.
   Choose $r$ **last**. For fixed $D,N$ and the finite list of shifts,
   [polynomial growth](BoxRank.lean) in $r$ gives some
   $h(D,r+N)\le2h(D,r)$. Taking $N$ larger than four times the covering
   constant gives the [contradiction](Transfer.lean).
5. For a Mahler orbit choose stages $s(n)$ with $q^{s(n)}$ comparable
   to $n$ and $|\alpha^{q^{s(n)}}|\le\exp(-n)$. The joint height of a
   row of the transition product increases additively. Its entries
   have logarithmic height $O(n)$ in a fixed number field. A trace-dual
   basis gives controlled rational coordinates. The Taylor expansions
   now have filtered degree cost at most one at every precision.
6. [Companion.lean](Companion.lean) passes from a scalar equation
   starting at any iterate to a finite system. If the first term occurs
   at index $j$, start the orbit at a $q^j$-th root of the argument.
   Meromorphic continuation promotes the germ identities to identities
   off isolated exceptions. On a sufficiently late tail the matrix
   entries are regular. [RegularDerivatives.lean](RegularDerivatives.lean)
   enlarges the system to include the derivatives, so all Taylor
   coefficients there belong to the approximation field.
7. For the finite trip back along the orbit, use
   [quotients of analytic germs](QuotientGerms.lean), with identities on
   punctured neighborhoods. At the evaluation point the chosen component
   is analytic. The first nonzero derivative of the denominator recovers
   its value by the product rule. This handles intermediate poles and
   cancellations without assigning arithmetic significance to the value
   of a quotient at a zero of its denominator.

[Adamczewski and Faverjon, Lemma 3.2](https://arxiv.org/pdf/2611.12396#page=10)
also give a regularization for scalar values. Steps 6 and 7 supply the
passage to arbitrary values within the proof here. The disjointness
with curve periods comes from the dimension estimates in steps 1–4.
