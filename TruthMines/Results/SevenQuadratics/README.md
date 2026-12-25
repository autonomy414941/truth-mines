# Seven-variable quadratics on progression-uniform sets

[Green's Problem 99(i)](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=47)
asks for conditions on a set $A\subseteq [1,X]$ giving the expected
number of solutions to a generic quadratic equation in seven variables.

## Result

Write $R_Q(A;n)$ for the number of ordered $x\in A^7$ with $Q(x)=n$,
allowing repetitions, and let $\alpha=|A|/X$.
For every fixed integral quadratic $Q$ satisfying the polynomial tests
below and every $\varepsilon>0$, there is a $\delta>0$ such that
for every $X\ge 1$ and every $A\subseteq [1,X]$ with
$$
\left|\sum_{x\in P}(1_A(x)-\alpha)\right|\le \delta X
$$
on every arithmetic progression $P\subseteq [1,X]$, we have
$$
\sup_{n\in\mathbb Z}
\left|R_Q(A;n)-\alpha^7R_Q([1,X];n)\right|\le\varepsilon X^5.
$$
This is [`seven_variables`](Solution.lean) (specified as `Claim.seven_variables` in [`Statement.lean`](Statement.lean)). The error is additive, including
for levels with few or no representations. The density can vary with $X$.
The conclusion requires no quantitative rate of decay for the discrepancy.

The formal hypothesis [`UniformAP`](Statement.lean) tests a residue class
up to a cutoff. Each such test is itself a progression or empty, and
any progression is a difference of two tests with the same modulus.
[Balanced.lean](Balanced.lean) uses that difference to handle a lower
cutoff. The coefficients of the linear terms are arbitrary. A constant
term can be subtracted from $n$.

## Relation to previous work

Green suggests this condition in eight variables in the comments on
Problem 99, citing his [eight-prime argument](https://doi.org/10.1007/s00039-025-00727-9).
[Pei](https://arxiv.org/abs/2612.23857) treats seven prime variables.
The five correlations in his Section 7 are the starting point here.
His Section 8 obtains a saving using a Gowers approximation for the prime
weights. We prove a saving for arbitrary bounded product weights by
ruling out simultaneous additive structure in five projections.

Specifically, for $q\ge 1$, $R=\mathbb Z/q\mathbb Z$ and seven functions
$f_i:R\to\mathbb C$ of absolute value at most one, put
$$
 T_r=q^{-7}\sum_{x\in R^7}e_q(rQ(x))\prod_{i=1}^7 f_i(x_i).
$$
There are constants $C,\eta>0$ depending only on $Q$ such that
$$
 \sum_{r\in R^\times}|T_r|\le Cq^{-1-\eta}.
$$
[`complete_power_saving`](Power.lean) states the equivalent inequality
for unnormalised sums. The same seven functions occur at all numerators.
No squarefreeness or coprimality with the minors of $Q$ is required.

## Geometry

Use five variables and two further variables. Write $a,b$ for the rows
coupling them, $L_i$ for the coordinate rows and $N_i$ for the rows of
the Hessian of the first five variables. Work on the kernel of $a,b$.
The tests in [Statement.lean](Statement.lean) require that

* $L_i,L_j,N_i$ are a basis for distinct $i,j$ and the coefficient of
  $L_j$ in $N_j$ is nonzero.
* The first three $L$ rows and the first three $N$ rows are separately
  bases. In these bases each of the two remaining rows of the respective
  system has three nonzero coefficients.
* With $l_{ki},n_{ki}$ the latter coefficients, the ratios
  $l_{3i}n_{4i}/(n_{3i}l_{4i})$ are pairwise distinct (indices start at zero).

Each test just clears denominators. The [kernel-checked example](Witness.lean) has
$a=(1,1,1,1,0)$ and $b=(1,2,-1,0,1)$, with the first block of the
quadratic given by the upper triangular matrix
$$
\begin{pmatrix}
1&0&2&-1&2\\0&1&1&2&0\\0&0&-2&2&-2\\0&0&0&-2&1\\0&0&0&0&-2
\end{pmatrix}.
$$

## Proof of the complete estimate

Work in $H=\ker(a,b)$ in $R^5$. Use normalized
correlations $A_i(u,v)=|\mathbb E_z f_i(z+u)\overline{f_i(z)}e_q(vz)|$.
For $T_r$ as above, Cauchy in the last two variables
and differencing give
$$
 |T_r|^2\le q^{-5}\sum_{x\in H}\prod_i A_i(F_i(r,x)),\qquad
 F_i(r,x)=(x_i,rN_ix).
$$
Here and below $r$ runs over units. For fixed $u$, the sum of $A_i(u,v)^2$
over $v$ is at most one. For a pair of different indices, prescribing
$F_i=(u,v)$ and $F_j=(u',v')$ fixes $r$ up to $O(\gcd(cu+du',q))$
choices by the first basis test, with $d\ne0$. Given $r$, the vector
has bounded multiplicity by the same test. Thus two squared factors
sum to at most $q^{2+o(1)}$ over $(r,x)$. Four factors suffice by Cauchy.
For pairs constrained to sets with at most $q^{o(1)}$ entries per
vertical fiber, [Pair.lean](Pair.lean) also counts with a weight equal
to the size of the annihilator of $x$. This is bounded by $\gcd(u,q)$,
and the sum over $u$ costs at most an extra divisor factor. These bounds
allow arbitrary moduli, including powers of primes dividing the minors.

We describe the power counting with $q^{o(1)}$ losses. The formal proof in
[SmallMass.lean](SmallMass.lean) and [Complete.lean](Complete.lean)
uses explicit integer powers throughout. Suppose the saving fails along a sequence. Discard small factors
using the four-factor bound and discard rows with more than
$q^{1+o(1)}$ terms by Cauchy in $r$. This leaves a set $E$ of
$q^{2-o(1)}$ pairs in which all five correlations are $q^{-o(1)}$ or
larger, with at most $q^{1+o(1)}$ elements per numerator.

**[Additive structure](Selection.lean).** Pass to a subset of the same exponent on which
each image $S_i=F_i(E)$ has small doubling. Indeed, the pair bound
controls the multiplicity over each point by $q^{1+o(1)}$. The
time-frequency translates indexed by any large subset of a large
correlation set have a common correlation with the original vector.
Their Gram matrix gives many edges with differences in a second large
correlation set. A dense graph argument, counting paths of length four,
gives the required subset. Repeat for all five images. Fixed sums and
differences now have size at most $q^{1+o(1)}$ by Plünnecke–Ruzsa
and vertical fibers at most $q^{o(1)}$ by translating by $S_i$.

**[Triple sums must be large](TripleLower.lean).** Put $B=\{(x,rx):(r,x)\in E\}$.
Count triples with prescribed numerators $r,s,t$, restricting their
pairwise differences to have annihilators of size $q^{o(1)}$. This
retains $q^{6-o(1)}$ inputs. To collide under addition in $B+B+B$,
their differences $d,e,f$ must satisfy
$$
 d+e+f=0,\qquad (s-t)e=(t-r)d.
$$
Write $g$ for the size of the annihilator of $d$. For fixed $r,d$,
there are at most $q^{1+o(1)}/g$ choices of $e$, since a small
nonzero integer multiple of $e$ belongs to the cyclic span of $d$.
Both $e$ and $f$ have annihilators of size at most $gq^{o(1)}$.
Their vertical fiber bounds and the $N$ basis therefore give at most
$gq^{o(1)}$ choices each for $s,t$. Each of the three differences costs
at most $q^{1+o(1)}$ representations at its prescribed numerator.
The weighted pair bound applied to $S_i-S_i$ gives
$\sum_{r,d}g\le q^{2+o(1)}$. Thus collisions total at most
$q^{6+o(1)}$, summed over numerator triples with collisions counted
within each triple. Cauchy gives $|B+B+B|\ge q^{3-o(1)}$.

**[Triple sums must be small](TripleUpper.lean).** On $B+B+B$ the first three projections
$(L_i x,N_i y)$ determine $(x,y)$ up to bounded multiplicity.
Consequently a $q^{-o(1)}$ fraction of the Cartesian product of the
three triple sumsets satisfy both remaining linear constraints.
Fix one free coordinate and use the other two, $i,j$. For each of
$k=3,4$ the two images under
$D_{ki}=\operatorname{diag}(l_{ki},n_{ki})$ and $D_{kj}$ must have
large overlap up to reflection and translation, by pigeonholing the
output in the corresponding small triple sumset. Use integer matrices
after clearing denominators. Ruzsa's triangle inequality therefore
relates the two dilations of $S_i$ through $S_j$. After alignment of
the first coordinates the second coordinates have distinct multipliers.
Their differences give a vertical set inside a small sumset, so $S_i$
has only $q^{o(1)}$ second coordinates. Doing this for the first three
indices leaves at most $q^{1+o(1)}$ possible pairs $(r,x)$, a contradiction.

## Passing to integers

Use [exact Fourier inversion](Inversion.lean) with modulus $M X^2$
for a sufficiently large fixed $M$. [Dirichlet approximation](Rational.lean) gives
$\alpha=r/q+\beta/X^2$, $q\le X$, $|\beta|\le X/q$.
Write $J=\lfloor|\beta|\rfloor$. For a fixed $q,J$ the sample sum
of absolute values, normalised by $X^7$, is
$O_Q((1+J)^d q^{-1-\eta})$ for some fixed $d$. Indeed,
[discrete summation by parts](Rectangles.lean) separates the residual
phase one monomial at a time. The resulting cutoffs are independent of
the numerator, and the total cost is polynomial in $1+J$.
The complete estimate controls large denominators, and progression
discrepancy handles bounded denominators and bounded offsets.

For $J\ge 1$ a [second estimate](Wide.lean) is needed. Use a
[nonnegative Fourier majorant](Fejer.lean) for the two Cauchy variables to impose
$\|\alpha a x\|,\|\alpha b x\|\ll 1/X$ on the differences. Bin each
correlation frequency at spacing $1/X$. The [squared maxima over bins](BinControl.lean)
have bounded sum for each shift. For fixed $x_i,x_j$ and two bins the
same relation as in the complete case bounds the possible numerators,
up to a bounded enlargement. In a unit offset interval each numerator
has boundedly many sampled frequencies. Each of $a x,b x,N_i x$ has
$O(X/(qJ))$ choices by [spacing](Lift.lean). The [pair estimate](OuterMass.lean) and Cauchy give
a bound $q^{-1+o(1)}J^{-3/2}$ per unit offset interval after summing
the normalized absolute values over numerators. This is summable in
the region $J\ge q^\kappa$ for any fixed $\kappa>0$.

[Domination.lean](Domination.lean) combines the bounds to get a summable
majorant $C q^{-1-\rho}(1+J)^{-5/4}$ for some $\rho>0$. Truncate
its tail, then choose $\delta$ to control the finitely many remaining
pairs using [the bound at rational points](RationalBounds.lean) and
[the transfer estimate](Narrow.lean). This gives cancellation with
one balanced input. [Replacement.lean](Replacement.lean) replaces the
indicators by the density one at a time.
