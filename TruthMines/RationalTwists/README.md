# Distinct quadratic twists with a rational point

[Results.lean](Results.lean) proves [Conjecture 1(ii) in Granville's preprint](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=3).
Let $F \in \mathbb Z[X]$ be separable over $\mathbb Q$ of degree at least five.
Write $n$ for the least even integer at least $\deg F$. Then for some $\kappa_F>0$,

$$
\#\{d\in\mathbb Z: |d| \le D,\ d \text{ squarefree},\
  \exists x,y\in\mathbb Q,\ y\ne0,\ d y^2=F(x)\}
\sim \kappa_F D^{2/n}.
$$

Granville's Theorem 2 gives the asymptotic assuming abc for split polynomials of degree at least 25.
Here `rational_twists` has just the degree and separability hypotheses. The constant is existential.
The proof uses the repository's [abc counting](../Results/AbcCounting/), [polynomial power-free](../PolynomialPowerFree/),
[joint radical](../Core/NumberTheory/Vojta/Unbounded/Switch/RationalJacobianBound.lean) and
[integral twist](../IntegralTwists/) results.

## From rational points to labels

Put $D=X^n$. Take $p=(a,b)$ with $b>0$ and $\gcd(a,b)=1$ and write $B(p)=b^nF(a/b)$.
The binary form has a simple zero at infinity in odd degree.
[Rational.lean](Rational.lean) proves that a signed squarefree $d$ occurs exactly when
$B(p)=d u^2$ for some such $p$ and positive integer $u$.
Indeed, $b^{n/2}y$ must be integral since its reduced denominator squared divides $d$.
Thus each $p$ with $B(p)\ne0$ has a unique label $d$.
Two difficulties remain. There is no height restriction on $p$, and the count must identify
all representatives of the same label.

## Cutting off the two tails

The polynomial cover of $F$ of degree $m$ gives an abc triple of size comparable
to $H^m$ at height $H=\max(|a|,b)$, outside finitely many primitive exceptions.
The radical is at most a constant times $H^{m+2-n}|B(p)|/u$ whenever $u^2\mid B(p)$.
[Extremes.lean](Extremes.lean) uses signed abc counting to handle large heights
and large square divisors. In particular the contribution above height $L\ge X$ is
$O_{F,\delta}(X^3 L^{-1+\delta})$ for $0<\delta<1$.

To avoid losing a factor $X^\delta$ near the main range,
[ManySquares.lean](ManySquares.lean) estimates a moment of $|B|/\mathrm{rad}(|B|)$.
[Blocks.lean](Blocks.lean) uses this bound on representatives of residue classes modulo $u^2$.
Remove their common divisor, which is coprime to $u$, and sum over its possible values.
For $Y\le u\le 2Y$ the number of admissible pairs of modulus and residue is $O_F(Y^{3+1/12})$.

After [Outliers.lean](Outliers.lean) we can work with $H\le X^{9/8}$ and $u\le X^{3/8}$
at a cost $O_F(X^{31/16})$. Put $U=XY^{1/3}$, so $|B(p)|\le 4U^n$ since $n\ge6$.
Above height $U$, separability confines the points to strips of width $O_F(U^3/H^2)$
on each dyadic shell. This width scale dominates the modulus.
[Sublevel.lean](Sublevel.lean) and [Medium.lean](Medium.lean) give $O_F(U^2/Y^4)$
points per residue, hence $O_F(X^2Y^{-1/4})$ per block.
Summing and then treating the height tail at bounded $u$ gives [tight](Tight.lean).
For each $\varepsilon>0$ one may impose $u\le T$ and $H\le LX$ with $T,L$
fixed and lose at most $\varepsilon X^2$ regular representatives for all large $X$.

## Repeated labels

For $B(p)=d u^2$ and $B(q)=d v^2$, the common prime support costs at most
$|d|uv=\sqrt{|B(p)B(q)|}$. Applying the joint radical bound to the two cover
values forces an algebraic relation once the height is large, because $n/2>2$.
For fixed $u,v$ and $q=(c,e)$, [Projection.lean](Projection.lean) puts
$(a/b,c/b)$ and $(a/b,e/b)$ on two proper plane curves.

Fix $b$ and consider the first of these curves. A [grid estimate](Grid.lean)
bounds the number of occupied cells linearly in the number of subdivisions.
In a cell containing points with distinct first coordinates, two points differ
by a bounded shift $(h,k)$ with $h\ne0$ in $(a,c)$.
[Shifts.lean](Shifts.lean) gives finitely many possibilities $c=ra+sb$
over $\mathbb Q$ for each such shift, outside a proper curve in $(a/b,b)$.
The other cells contribute arbitrarily little after choosing the cell size large.
Doing this also for $e$ gives [finite_moves](Repetitions.lean).
For fixed $T,L$ and any tolerance, finitely many rational matrices $M$
account for every repetition $q=Mp$ in the window, except for a set of
**first representatives** of size at most the tolerance times $X^2$ for all large $X$.

## Counting once and proving positivity

Choose the least $a/b$ for each label in the finite window.
[Earlier.lean](Earlier.lean) tests for an earlier representative via one matrix,
including the signed equality $v^2 B(p)=u^2 B(q)$. Once the label is squarefree,
every common divisor of the coordinates of $q$ divides $v$. This makes the
primitivity check finite even for singular matrices.
For finite local tests and polynomial sign conditions, [Compact.lean](Compact.lean)
proves convergence after division by $X^2$ by counting residue classes on half-open
cells and controlling signs on closed cells. [Sieve.lean](Sieve.lean) removes the
local cutoff using a common-divisor estimate and a large-square-divisor tail.

[Distinct.lean](Distinct.lean) passes from finite comparisons to the actual minimum
in each fibre. [Limit.lean](Limit.lean) removes both cutoffs.
Finally a small positive quadrant supplies $\gg_F X^2$ primitive representatives
with $0<|B(p)|\le X^n$ after discarding the finite exceptions.
Keep sufficiently many through the tail and matrix approximations.
One good point in a fibre bounds the entire truncated fibre by the number of matrices,
so [Positive.lean](Positive.lean) gives $\gg_F X^2$ distinct twists.
