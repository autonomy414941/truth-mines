# High multiplicities of Dedekind zeta zeros

Let $M$ be a number field admitting a faithful action by
$\mathrm{SL}_2(\mathbf F_q)$ with $q\ge4$ even. Write $N_M(X)$ for the
number of nontrivial zeros with $|\operatorname{Im}s|\le X$, and
$N_{M,\ge n}(X)$ for the count restricted to zeros of order at least
$n$. Both counts weight each zero by its order. Then

$$
\liminf_{X\to\infty}\frac{N_{M,\ge q+1}(X)}{N_M(X)}
\ \ge\ \frac{(q+1)(q-2)}{2q(q-1)}.
$$

[Density.lean](Density.lean) proves this as `Split.density`. In particular,
`Split.high_zeros` gives zeros of order at least $q+1$ at unbounded
height. For $q=4$ the bound is $5/12$ for multiplicity at least five.
The bound tends to $1/2$ as $q$ grows.

There are also many **distinct** zeros. For every $H\le G=\mathrm{SL}_2(\mathbf F_q)$
in even characteristic, let $n$ be the multiplicity of any irreducible
constituent of the action on $G/H$. For the Dedekind zeta function of
$M^H$, [CriticalOrders.lean](CriticalOrders.lean) proves both conclusions
of `Split.frequent_constituent` for zeros of order at least $n$.

* At every sufficiently large height bound $T$ there are
  $\gg T\log T$ such zeros on the critical line with $|\gamma|\le T$
  whose ordinates $\gamma$ are pairwise at least $1/\log T$ apart.
* For every sufficiently large $t$, those in
  $|\gamma-t|\le A/\log\log t$ have **total order**
  $\gg \log t/\log\log t$. The constants may depend on the field and
  the threshold. This second assertion counts multiplicities.

These statements apply to any continuation satisfying the series
specification in [FormalConjectures.lean](../../Core/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean).
The proof uses the extended Riemann hypothesis proved there.
`zeta_specification` verifies the specification for the function used
to count orders. Uniqueness away from the pole identifies both the
values and the orders for every other such continuation.

For odd $q>3$ and a faithful action of the larger group
$\mathrm{PGL}_2(\mathbf F_q)$, the [odd projective case](#odd-projective-general-linear-groups)
also reaches the largest irreducible degree $q+1$ whenever $q$ is
one modulo four or a power of three. Both odd arguments use the full
$\mathrm{PGL}_2$ action, including dilations by nonsquares. For $\mathrm{PSL}_2$ alone,
[the odd special linear case](#odd-projective-special-linear-groups)
gives order $q-1$ for every odd $q\ge7$ and includes primitive fixed fields.
In even characteristic [additional conjugacies](#field-automorphisms-and-permutations-of-factors)
give the largest degrees of semilinear extensions and wreath products
in the ranges below.

## Relation to the open problem

[Hu, Kaneko, Martin and Schildkraut, Conjecture 6.2](https://arxiv.org/abs/2107.03269)
asks for infinitely many nontrivial zeros of order at least $m$ when a
Galois group has an irreducible representation of degree $m$. In this
even characteristic family $\mathrm{SL}_2=\mathrm{PSL}_2$ and $q+1$ is
the largest irreducible degree. In their paper, Lemma 5.4(3) embeds the Borel
subgroup $\mathrm{AGL}_1(q)\le\mathrm{PSL}_2(\mathbf F_q)$ (and Lemma 5.5
treats odd $q$, citing Browkin's degree $q-1$ bound for $\mathrm{AGL}_1(q)$),
giving the threshold $q-1$. The argument below exploits
the normalizer of the split torus as well. It requires neither
Artin holomorphy on the critical line nor a zero location hypothesis.

[Density.lean (Transport)](Density.lean) passes to the field fixed by the given
action. The ground field may vary, and the full automorphism group can
be larger. [Density.lean (Continuation)](Density.lean) identifies the orders
in the proof with those of the canonical meromorphic continuation `zeta` of
the ideal-counting series (used by `Split.density`, `Split.high_zeros`, and
`Split.constituent_density`). For the critical-line frequency theorems
(`Frequent`), the uniqueness theorem in
[FormalConjectures.lean](../../Core/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean)
transfers the conclusions to every continuation satisfying `IsDedekindZeta`.

More generally, [AllMultiplicities.lean](AllMultiplicities.lean) treats
**every intermediate field** $M^H$ and every complex irreducible $V$
of this group. A positive lower proportion of the zeros of $\zeta_{M^H}$
have order at least $\dim V^H$. This is the multiplicity of $V$ in the
permutation representation on $G/H$. In particular this proves the
prediction of Conjecture 6.1 of the same paper in this family, even
when $M^H$ has no nontrivial automorphisms. The proof for all $H$ is
[outlined below](#full-multiplicity-in-every-intermediate-field).

## Fixed fields

Write $B,T,D$ for the upper triangular, diagonal and monomial subgroups
of $\mathrm{SL}_2(\mathbf F_q)$. Write $P_H$ for the permutation character on
cosets of $H$. The calculation in [Density.lean (Permutation)](Density.lean) gives

$$
P_1+qP_B=2P_D+(q-1)P_T .
$$

It uses conjugation by translations to remove an upper-right entry
when the diagonal entries are distinct. All nonidentity unipotents
are conjugate, including the antidiagonal matrices.

With $m_H$ the order of the zeta function of the corresponding fixed
field, the quadratic extension from the $D$-field to the $T$-field
gives $m_T\ge m_D$ away from the pole. Hence

$$
m_1=m_B+(q+1)(m_D-m_B)+(q-1)(m_T-m_D)
\ \ge\ m_B+(q+1)(m_D-m_B).
$$

[Density.lean (FixedFields)](Density.lean) proves this inequality and the
relevant field degrees in the class field theory and Artin formalism
of the arithmetic library. A positive integer excess $m_D-m_B$ forces
a zero of order at least $q+1$ upstairs. At every point of the open
strip the contribution to $N_{M,\ge q+1}$ is at least
$(q+1)(m_D-m_B)$, including when the right side is negative.
[Density.lean (Excess)](Density.lean) sums this inequality.

## Counting zeros

[ZeroCounts.lean (ZeroProduct)](ZeroCounts.lean) estimates a three-point difference
of log moduli using a finite product over the zeros of an entire
function. Subtracting the affine part makes a subquadratic growth
hypothesis sufficient. [ZeroCounts.lean (Tauberian)](ZeroCounts.lean) converts convergence
on the functions $t\mapsto\log(1+b/t^2)$ for every $b>0$ to convergence
on a sharp interval cutoff. The constant follows by integrating the
Stieltjes kernels on the positive half-line.

[Density.lean (RiemannVonMangoldt)](Density.lean) proves
$N_M(X)\sim([M:\mathbf Q]/\pi)X\log X$. For the analytic input we use
a centered Tate integral, multiplying the completed zeta function by
$(1-e^{-s})(1-e^{1-s})$. The integral is entire and bounded on the
middle strip. Local Fourier transforms and the gamma factors control
the exterior. The same counting argument applied to the auxiliary
factor shows that its zeros contribute $o(X\log X)$. Nonvanishing
on the boundary and a finite correction at $0,1$ leave precisely the
nontrivial count.

The two fixed fields have degrees $[M:\mathbf Q]/(2(q-1))$ and
$[M:\mathbf Q]/(q(q-1))$ for $D$ and $B$ respectively. Taking the
difference of their main terms gives the stated lower bound.

## A bound for small stabilizers

For even $q$ and $G=\mathrm{SL}_2(\mathbf F_q)$ acting faithfully on $M$,
[EvenCharacters.lean (SmallStabilizers)](EvenCharacters.lean) gives a certificate for

$$
\liminf_{X\to\infty} \frac{N_{M^H,\ge n+1}(X)}{N_{M^H}(X)}
\ge 1-|H|\left(\frac n q+\frac{1}{|G|}\right).
$$

The bound holds for every subgroup $H$ and is positive whenever
$1\le n$ and $n|H|<q$. To see why, let $U$ be the translations,
of order $q$, and write $m,a,b$ for the orders at the same point
for $M,M^U,M^G$. The Frobenius relation shows that $w=(m-a)/(q-1)$
is an integer. It is nonnegative by monotonicity in a Galois extension.

If $w=0$, [EvenCharacters.lean (InvolutionOrders)](EvenCharacters.lean) propagates the
equality to all intermediate fields. In particular $m_H=b$. If $w>0$,
then $nw\ge n$. In both cases the contribution of zeros of $M^H$ of
order at most $n$ is bounded above by $nw+b$. Subtract this from
$m_H$ and use the field degrees to get the bound, as in
[EvenCharacters.lean (InvolutionModel)](EvenCharacters.lean).

## Odd projective general linear groups

Suppose now that $M$ has a faithful action of $\mathrm{PGL}_2(\mathbf F_q)$,
where $q>3$ is odd. [ProjectiveZeros.lean (SquareOrders)](ProjectiveZeros.lean) and
[ProjectiveZeros.lean (TernaryOrders)](ProjectiveZeros.lean) prove the ERH-free certified
density bounds (`square_certificate` and `ternary_certificate`, which yield
weighted lower proportions via `certified_le` in [Heilbronn.lean (Certified)](Heilbronn.lean))
at **order at least $q+1$**; [ProjectiveZeros.lean](ProjectiveZeros.lean)
bundles each weighted proportion with the ERH-dependent critical-line
`Frequent` conclusion (`projective_square` and `projective_ternary`):

| Hypothesis | Weighted lower proportion (ERH-free) |
| --- | --- |
| $q\equiv1\pmod4$ | $1/q$ |
| $q$ a power of three | $(q-3)/(q(q-1))$ |

Combined with ERH in [ProjectiveZeros.lean](ProjectiveZeros.lean), both
hypotheses also give the separated count and short-interval mass stated
above, now for $M$. The proof of `Odd.frequent_irreducible` treats
every irreducible degree. The larger group matters here. For instance,
the argument uses the conjugacy of all nonidentity translations in
$\mathrm{PGL}_2$, which need not hold in $\mathrm{PSL}_2$.

Let $U$ be the translations, $C$ the square dilations, and $B=CU$.
These last two are the split torus and Borel of $L=\mathrm{PSL}_2$.
Write $m$ for the upstairs order and $a,c,b,\ell$ for the orders in
the fixed fields of $U,C,B,L$. At each point of the open strip,
[ProjectiveTrace.lean (ProjectiveOrders)](ProjectiveTrace.lean) gives

$$
m=a+(q-1)w,\quad c=b+2w,\quad 0\le b\le a,\quad 2\mid a-b
$$

for a nonnegative integer $w$. The two Frobenius subgroups with
kernel $U$ give the first two relations. The outside coset of $C$
in its dihedral extension consists of conjugate reflections, giving
$c\equiv m\pmod2$.

When $q\equiv1\pmod4$, let $e$ be the order for the involution
in $C$ and $n$ the order for a nonsplit torus of $L$. The two
torus averages satisfy

$$
 c+n=4w+2\ell.
$$

[ProjectiveTrace.lean (TraceFibers)](ProjectiveTrace.lean) counts matrices of a given trace
in $\mathrm{SL}_2$. For each trace, the characteristic roots lie in
the split or the norm-one torus, with both tori contributing at
traces $\pm2$. Separating the central matrices from the other matrices
at those two traces gives the [average identity](ProjectiveTrace.lean)
and hence [the relation for orders](ProjectiveZeros.lean).

The involution inverts the nonsplit torus, giving $m\le2e+n$.
The affine comparison gives $m-a\le2(e-b)$. Thus
$d=b+m-2e-2\ell$ is at most both $a-b$ and $2w$. If $d>0$, then
$a\ge2$ by parity and $w\ge1$, so $m\ge q+1$. The same bounds
give $(q+1)d\le2m$. Summing this minorant with its degree weights
gives the [first bound](ProjectiveZeros.lean).

In characteristic three, a nonzero translation rotates the three
involutions of a Klein four group. The [tetrahedral comparison](ProjectiveTrace.lean)
bounds $a$ above by the order $r$ for the Weyl involution. Since
$2r-m\le c$, the case $w=0$ forces $a=b$. Consequently $a-b>0$
again forces $w\ge1$ and $a\ge2$. Summing the minorant $a-b$ gives
the [second bound](ProjectiveZeros.lean).

### Why the threshold is the maximum degree

[ProjectiveZeros.lean (ProjectiveDegree)](ProjectiveZeros.lean) proves that the largest
complex irreducible degree is $q+1$ for every odd $q>3$. Here $m,a,b$
stand for the dimensions of the representation and its $U$- and
$B$-invariants. If $a>0$, some line of $U$-invariants is stable under
the full affine group. Frobenius reciprocity bounds $m$ by its index
$q+1$. If $a=0$, the indicator bound gives $m\le q-1$.

For the latter bound, the [square-map calculation](ProjectiveTrace.lean)
uses $A\mapsto[A+I]$ for $A\in\mathrm{SL}_2$ of trace different
from $-2$. Its square is $[A]$, and its image consists of all classes
of nonzero trace. Subtracting the exceptional trace fiber in
[ProjectiveZeros.lean (ProjectiveIndicator)](ProjectiveZeros.lean) gives the indicator
$\dim V^L+(m-a)/(q-1)$. Finally, $|U|<|B|$ forces an irreducible
with $a>b$. Parity implies $a\ge2$, and triviality on $U$ would imply
triviality on $B$ by normal generation. The positive drop $m-a$ is
therefore at least $q-1$, giving equality in the index bound.

## Field automorphisms and permutations of factors

Two further cases of [Conjecture 6.2 of Hu, Kaneko, Martin and
Schildkraut](https://arxiv.org/pdf/2107.03269#page=8) come from
conjugacies in the full automorphism group of the number field.
Let $q$ be even and write $D_K(m)$ for the lower limit of
$N_{K,\ge m}(X)/N_K(X)$, counting with multiplicity as above.
[OrbitOrders.lean](OrbitOrders.lean) gives each bound together with
both conclusions of `Frequent` at the same threshold.

* **Field automorphisms.** Let $q=2^f$ with $f\ge3$ and $f=rd$
  for positive integers $r,d$. Suppose $\mathrm{SL}_2(\mathbf F_q)$
  acts faithfully on $M$. For every nonzero $a$, suppose the images
  of $\operatorname{diag}(a,a^{-1})$ and its $2^r$-th power are
  conjugate in $\operatorname{Aut}(M)$. Then `Split.field_orders` gives
  $D_M(d(q+1))\ge (q+1)\varphi(q-1)/(2q(q-1))$.
  This includes the extension by the order-$d$ group of field
  automorphisms. For $q=8$ and $d=3$ the bound is $27/56$ at order 27.
* **Permuted factors.** Suppose $\mathrm{SL}_2(\mathbf F_q)^n$ acts
  faithfully on $M$ and the images of every tuple and each permutation
  of that tuple are conjugate in $\operatorname{Aut}(M)$. This holds
  for the full wreath product with $S_n$. If $2n+2\le q$,
  `Wreath.permutation_orders` gives

$$
D_M(n!(q+1)^n)\ge
\left(\frac{q+1}{2q(q-1)}\right)^n
\prod_{j=0}^{n-1}(q-2-2j).
$$

For $q=8$ and $n=2$ the bound is $243/1568$ at order 162. Restricting
to just one factor would give order nine.

The degree comparisons for the named groups use ordinary character
theory outside Lean. For the semilinear extension the largest degree
is $d(q+1)$ by [White, Theorem A](https://www.math.kent.edu/~white/papers/autpsl2.pdf#page=2).
For the wreath product an irreducible occurs in the induction of
a constituent of its restriction to the direct power. This bounds
the degree by $n!(q+1)^n$. Choose $n$ distinct characters among the
[$(q-2)/2$ irreducibles of degree $q+1$](https://www.math.kent.edu/~white/papers/autpsl2.pdf#page=4).
Their external tensor product has trivial stabilizer in $S_n$.
Its induction has inner product one with itself by restriction and
Frobenius reciprocity, so the bound is attained.

The proofs use linear characters of the upper triangular group $B$
inflated from its diagonal quotient. At a given zero let $w_\chi$ be
the nonnegative integer coefficient of such a character in the
restricted Heilbronn character and $m$ the order upstairs.
[OrbitOrders.lean (PrincipalBound)](OrbitOrders.lean) proves
$2m\ge(q+1)\sum_{\chi\ne1}w_\chi$.
[OrbitOrders.lean (Slices)](OrbitOrders.lean) preserves positivity when taking a coefficient
in one factor, so the inequality iterates with constants $2^n$ and
$(q+1)^n$. In the first case each faithful character has $2d$ different
powers with exponents $\pm2^{rj}$, $0\le j<d$, of equal weight.
In the second case the signed permutations of a tuple with all
coordinates nontrivial and distinct up to inversion have $2^nn!$
different images of equal weight. An orbit of positive weight forces
the stated order.

[OrbitOrders.lean (CharacterMass)](OrbitOrders.lean) counts the selected characters.
Summing over a subgroup gives a fixed-field order by orthogonality.
Subtraction on the subgroup lattice isolates generators of each cyclic
subgroup. Both selections are closed under changing generators, so each
selected character contributes $[M:\mathbf Q]/|B|$ on average, with
$|B|^n$ in the product case.

## Odd projective special linear groups

Let $G=\mathrm{PSL}_2(\mathbf F_q)$ for odd $q$ act faithfully on $M$,
and put $K=M^G$. Write $U,B,T,D$ for the projective translation,
Borel, split torus and split torus normalizer subgroups of $G$.
[ProjectiveSpecialOrders.lean](ProjectiveSpecialOrders.lean) proves
the following bounds and `Frequent` in each case.

| Theorem | Field | Hypotheses | Order at least | Weighted lower proportion |
| --- | --- | --- | --- | --- |
| `Odd.regular_orders` | $M$ | $q\ge7$ | $q-1$ | $(q-5)/(4q)$ |
| `Odd.dihedral_fixed_orders` | $M^D$ | $q\equiv7\bmod 8$ | $2$ | $(q-1)/(2q)$ |
| `Odd.tetrahedral_orders` | $M^H$ for a constructed tetrahedral $H$ of order 12 | $q\equiv1\bmod 12$ | $\lfloor q/12\rfloor$ | $(q-3)/(2q)$ |

The first result reaches the irreducible degree $q-1$ for every odd
$q\ge7$. The affine subgroup with square dilations in
[Hu et al., Lemmas 5.4 and 5.5](https://arxiv.org/pdf/2107.03269#page=7)
has degree $(q-1)/2$ on the orbit of a nontrivial translation character.
The larger degrees $q$ and $q+1$ remain outside this result for
$\mathrm{PSL}_2$ alone. The bound improves to $1-2/q$ when
$q\equiv1\bmod 4$ by `Odd.regular_certificate` and `certified_le`.

For both fixed fields Lean also proves that an irreducible constituent
of the coset representation occurs at least as many times as the order
threshold. For $D$ and $q\ge23$, the extension over $K$ has no proper
intermediate field and is nonnormal. The tetrahedral construction has
these properties for prime $q\equiv13\bmod 24$ with $q\bmod 5\in\{2,3\}$.
For example $q=157$ gives order at least 13 on a lower proportion
$77/157$. These are primitive cases singled out after
[Conjecture 6.1](https://arxiv.org/pdf/2107.03269#page=8) whenever the
threshold is at least two. For $q=13$ the tetrahedral bound gives only
one. The normal closure in the primitive cases is $M$ since $G$ is
simple and the stabilizer is proper. This last identification is the
usual Galois correspondence.

Write $m,m_J$ for the orders in $M,M^J$. For $q\equiv7\bmod 8$,
[ProjectiveSpecialOrders.lean (FourDivides)](ProjectiveSpecialOrders.lean) proves
$4\mid 2m_D-m_U-m_B$ by comparing a four group and the dihedral
group. A positive difference forces $m_D\ge2$.
For $q\equiv3\bmod 4$ one uses $w=m_D$ or $m_T-m_D$ according to
the residue modulo eight. Positivity of $2w-m_U-3m_B$ forces
$m_T-m_B\ge2$, hence $m\ge q-1$ by the affine identity.

For $q\equiv1\bmod4$, let $C$ have index two in $T$, put $t=|T|$
and $e=m_{UC}-m_{UT}\ge0$. Comparing the two dihedral subgroups
and the two affine subgroups gives $2t\mid m-m_U-te$ in
[ProjectiveSpecialOrders.lean (RefinedOrders)](ProjectiveSpecialOrders.lean). The trivial stabilizer and
the tetrahedral stabilizer use this same congruence. For the latter,
the seven cyclic subgroups partitioning its nonidentity elements give
$m\le12m_H+7m_U$. Summing the resulting pointwise bound yields the
last row. The same calculation with invariant dimensions gives the
constituent lower bound. [ProjectiveSpecialOrders.lean (Maximal)](ProjectiveSpecialOrders.lean) and
[Tetrahedral.lean (TetrahedralMaximal)](Tetrahedral.lean) prove maximality
in the indicated ranges.

## Distinct zeros at the mean spacing

[CriticalOrders.lean (Abundance)](CriticalOrders.lean) gives a way to turn a positive lower
proportion **weighted by order** into a lower bound for **distinct**
zeros. By `onLine` in [CriticalOrders.lean](CriticalOrders.lean) all
nontrivial zeros of $\zeta_K$ lie on the critical line. For fixed $n$,
if the weighted lower proportion
of zeros of order at least $n$ is positive, at every sufficiently large
$T$ one can select at least $cT\log T$ such zeros up to absolute
height $T$, with all ordinates separated by at least $1/\log T$.
Here $c>0$ may depend on $K$ and $n$.

Take $s=3/2+it$, and put $J_j(f,s)=(-1)^j(f'/f)^{(j)}(s)/j!$.
For $u=\log|f|$ we use the additive functional
[defined in Probe.lean](ProbeZeta.lean)

$$
100N\big(u(s+2)-u(s)+2u(-2)-2u(-1)\big)
+\operatorname{Re}\sum_{j=0}^{N-1}(N-j)
  \big(J_j(f,s)-J_j(f,s+2)\big).
$$

It vanishes on exponentials of affine functions. Applied to the
linear factor at $\rho=1/2+i\gamma$, it gives a nonnegative kernel
which is at least $N^2/4$ if $N|t-\gamma|\le1/2$.
[ProbeZeta.lean (Kernel)](ProbeZeta.lean) proves this by a triangular sum of powers
of $(s-\rho)^{-1}$. On finite products these estimates add.
[ProbeZeta.lean (FlatLog)](ProbeZeta.lean) controls the zero-free remainder by
Cauchy estimates after removal of the affine part of its logarithm.

Write $M(t)$ for the total order in that short interval. Applying this
to the completed zeta function with its poles accounted for, shifting
the gamma factors by two, and truncating the logarithmic derivative
series gives, for $|t|\ge2$,

$$
N^2 M(t) \ll_K N\log(3+|t|) +
\left|\sum_{m\le e^{32N}} b_m m^{-it}\right|,
\qquad
b_m=\Lambda_K(m)(1-m^{-2})m^{-3/2}
\sum_{j=0}^{N-1}\frac{(N-j)(\log m)^j}{j!}.
$$

Here $\Lambda_K$ groups prime ideal powers by norm. The last sum in
$b_m$ is bounded by both $Nm$ and $N4^N m^{1/4}$. The latter pays
for the tail and the former, together with the simple pole of the
logarithmic derivative at one, gives $\sum b_m^2\ll_K N^4$.
See [PoissonLimit.lean (Taper)](PoissonLimit.lean) and [CriticalOrders.lean (Truncate)](CriticalOrders.lean).

Take $N=\lfloor(\log T)/64\rfloor$ and sample at spacing $1/(64N)$.
For distinct $m,n$ the difference of the logarithms is at least
$e^{-32N}$ in absolute value, and at most $32N$. A geometric sum
therefore bounds the off-diagonal terms without aliasing.
[CriticalOrders.lean (MeanSquare)](CriticalOrders.lean) and [CriticalOrders.lean (Energy)](CriticalOrders.lean)
give an $O_K(T\log T)$ bound for the sum of the squared cell counts.
Cauchy–Schwarz now forces $\gg_{K,n}T\log T$ occupied cells.
[CriticalOrders.lean (Selection)](CriticalOrders.lean) keeps one parity class of cells and
one zero per retained cell, giving the claimed spacing.

## Every sufficiently high short interval

A global lower density by itself allows large gaps. The proof in
[CriticalOrders.lean (ShortIntervals)](CriticalOrders.lean) uses the pointwise inequality
that produced the density bound. Write $m_K(z)$ for the order at a
nontrivial zero and zero elsewhere. A certificate in
[Heilbronn.lean (Certified)](Heilbronn.lean) gives a rational linear combination
$m=\sum_i a_i m_{K_i}$ with $w=\sum_i a_i[K_i:\mathbf Q]>0$ such that

$$
m(z)\le \ell\,m_K(z)\,\mathbf1_{m_K(z)\ge n}
$$

for a fixed positive integer $\ell$. Negative values of $m$ are allowed.
[CriticalOrders.lean (LocalMass)](CriticalOrders.lean) evaluates the signed sum against

$$
Q_N(y)=\operatorname{Re}\sum_{j=0}^{N-1}(N-j)(1+iy)^{-j-1}.
$$

With $N\to\infty$ and $4^N=o(\log t)$, the sum of
$m(\rho)Q_N(t-\operatorname{Im}\rho)$ divided by $N\log t$ tends to
$w/2$. Here one takes $t$ sufficiently large and then sums in every
sufficiently large disk, whose radius may depend on $t$.

For the normalization, [PoissonLimit.lean (PoissonComparison)](PoissonLimit.lean)
compares the logarithmic increment from $1/2+a+it$ to $1/2+a+2+it$
with the kernel $a/(a^2+y^2)$ times $2+O(1/a)$. The first logarithmic
derivative compares Poisson sums at $a$ and $a+2$ with bounded error.
Taking arbitrarily large fixed even $a$ determines the leading term
at $a=2$. [PoissonLimit.lean (LocalLimit)](PoissonLimit.lean) then bounds the error in
passing to $Q_N$ by $O_K(N4^N+\log t)$.

Choose a sufficiently large fixed integer $k$ and put
$M=\lfloor\log\log t/(8k)\rfloor$, $N=kM$. By
[ProbeZeta.lean (Vertical)](ProbeZeta.lean), $0\le Q_N\le N^2$, and when
$M|y|\ge4$ we have

$$
M Q_N(y) \le 4\sum_{j=1}^M Q_j(y).
$$

[CriticalOrders.lean (WindowBound)](CriticalOrders.lean) uses the shorter sums for $K$ to
bound the contribution outside the window by $O_K(M\log t)$. Increasing
$k$ makes this less than half the lower bound from the signed sum
after division by $\ell$. The bound $Q_N\le N^2$ now gives the claimed
total order inside the window.

## Irreducible degrees and the Gelfand model

[ProjectiveZeros.lean (EvenMaximum)](ProjectiveZeros.lean) gives the statement with an
arbitrary complex irreducible of the even group as input. For $q>2$
the maximum degree is exactly $q+1$. The proof uses the
translation subgroup to bound the dimensions of irreducibles.

Write $d$ for the degree, $a$ for the dimension of translation
invariants, and $z$ for that of group invariants. Averaging the
alternating part of the tensor square in [LinearCore.lean (Indicator)](LinearCore.lean)
gives the Frobenius–Schur upper bound. Outside the $q^2$ solutions of
$g^2=1$ the square map permutes the elements, by odd order.
[EvenCharacters.lean (SquareSum)](EvenCharacters.lean) then evaluates the indicator as
$z+(d-a)/(q-1)$. The Frobenius relation gives integrality, and the
translations normally generate the whole group. It follows that

$$
d+(q-1)z=q-1+a.
$$

Thus every irreducible occurs once in the Gelfand model given by the
difference of the regular and translation coset representations divided
by $q-1$, plus the trivial representation. Twice the dimension of
dihedral invariants equals $a$ plus the dimension of Borel invariants.

[EvenCharacters.lean (EvenDegrees)](EvenCharacters.lean) proves that each coset of the
dihedral subgroup contains a solution of $x^2=1$. Given a matrix with
nonzero diagonal entries, right multiplication by
$\operatorname{diag}(u,u^{-1})$ equalizes them if $u^2$ is the ratio
of the second to the first. Such a square root exists in the even field.
If a diagonal entry is zero, the off-diagonal entries are both nonzero
and we can first interchange the columns. The resulting trace is zero,
so Cayley–Hamilton gives the claim. This makes the dihedral coset
representation multiplicity-free by [LinearCore.lean (Gelfand)](LinearCore.lean).
Hence $a\le2$. For $q>2$ the larger index of the
dihedral subgroup forces a constituent with $a=2$ and no Borel
invariants. This attains $d=q+1$.

## Full multiplicity in every intermediate field

[AllMultiplicities.lean](AllMultiplicities.lean) proves
`Split.constituent_density`. For every $H\le G=\mathrm{SL}_2(\mathbf F_q)$
in even characteristic and every complex irreducible $V$, write
$n=\dim V^H$. Then

$$
\liminf_{X\to\infty}
\frac{N_{M^H,\ge n}(X)}{N_{M^H}(X)}>0.
$$

This recovers the Galois threshold by taking $H=1$ and gives the full
permutation multiplicity in the non-Galois case, even when it grows
with $q$. The proof uses no location hypothesis on the zeros.

Here is the argument for $n\ge2$ and $q>2$. Put $h=|H|$ and let $j$
count the involutions in $H$. For a class function $v$ let $a_J$ denote
its average on $J$, and put $w=(v(1)-a_U)/(q-1)$. The two applications
are the character of $V$ and the local Heilbronn character at a zero.
In the latter case $a_J$ is the order for $M^J$.

[TwoTori.lean](TwoTori.lean) partitions the nonidentity semisimple
elements of $H$ using their centralizers in $H$. Each such centralizer
$C$ of order $c$ is abelian, and its normalizer has order $c$ or $2c$.
Its conjugates account for $(c-1)/|N_H(C)|$ of the group. Distinct
orbits account for disjoint sets. Since $c\ge3$ and the identity is
left over, one can list the representatives as $C,D$, counting an
orbit twice if its normalizer equals the centralizer, and filling an
empty position with the trivial group. Writing $d=|D|$, this gives

$$
h(1/c+1/d)=2(1+j),\qquad
2h a_H=h(a_C+a_D)-2jqw .
$$

For the character of $V$ we have $w=1$. If $C$ lies in a split torus,
it yields an affine subgroup $U\le K\le B$ with
$a_C=(q-1)w/c+a_K$ in both applications. If both tori split, write $K,J$
for their affine subgroups. The two affine multiplicities for $V$ are
at most two and have equal parity. When their sum is at most two,
the difference of the orders for $M^B$ and $M^G$ detects enough zeros.
Otherwise both multiplicities are two. Then $K$ and $J$ each fix all
of $V^U$, and their join $L$ is proper in $B$. The difference of the
orders for $M^L$ and $M^B$ works by parity. In both cases the difference,
when positive, forces order at least $n$ and is bounded above by that
order. See [AllMultiplicities.lean (SplitDensity)](AllMultiplicities.lean).

If $C$ does not split, [AllMultiplicities.lean (NonsplitMultiplicity)](AllMultiplicities.lean)
proves $c\dim V^C\le q+1$. Apply the same partition to the whole
group and the squared absolute character. The split and nonsplit
maximal tori have orders $q-1$ and $q+1$. The sum of the two squared
restriction norms is $2(\dim V+\dim V^U)$. The split torus contributes
at least $\dim V+2\dim V^U$ by $r^2\ge3r-2$ on integer multiplicities.
Thus restriction to the nonsplit torus is multiplicity-free.

When only $D$ splits, [AllMultiplicities.lean (MixedSizes)](AllMultiplicities.lean) proves $d<c$
by counting involutions over their fixed points. Substitution then gives
$h(n-1)\le q+(h/2)(1/c-1/d)<q$. When neither splits, the bound is
$h(n-1)\le q+1+j-h<q$. The fixed-field estimate applies in either
case.

For $q=2$ the sum of squares of the irreducible degrees is six, so
$n\le2$. If $n=2$, then $\dim V\ge2$ and $[G:H]\ge n\dim V\ge4$.
Consequently $|H|=1$ and the small-stabilizer bound applies directly.

## Module layout

The proof is organized into 16 cohesive Lean 4.35 `module` files plus the untouched `Statement.lean` and `Solution.lean` entrypoints:

| Module | Role |
| --- | --- |
| [`Statement.lean`](Statement.lean) | Headline claim definitions and specifications |
| [`ZeroCounts.lean`](ZeroCounts.lean) | Hadamard finite products, Stieltjes transforms, moment approximations, Tauberian counting, weights, and strip zero sums |
| [`CompletedZeta.lean`](CompletedZeta.lean) | Functional-equation dual, archimedean Gamma factors, Dirichlet series, strip growth, pole factor, counting integral, and reflection |
| [`Density.lean`](Density.lean) | Cosets, split torus in even characteristic, zeta orders, Riemann-von Mangoldt main terms, fixed-field bounds, and `Split.density` |
| [`LinearCore.lean`](LinearCore.lean) | Rank-two matrices, coset characters, Gelfand criterion, Frobenius-Schur indicator, involutions, PSL₂/PGL₂ subgroups, Frobenius identities, and odd-order structure |
| [`Heilbronn.lean`](Heilbronn.lean) | Conjugate sums, local Heilbronn character and bounds, Aramata-Brauer, rigidity, abelian Fourier coefficients, character weights, signed counting, and certified minorants |
| [`EvenCharacters.lean`](EvenCharacters.lean) | Centralizer trace coordinates, square map, translation degree, Borel parity, Gelfand model, irreducible degree bounds, involution models, and small-stabilizer density |
| [`TwoTori.lean`](TwoTori.lean) | Semisimple centralizers and orbits, two-tori formulas, torus means, Borel characters, abelian orders, and class averages |
| [`AllMultiplicities.lean`](AllMultiplicities.lean) | Split parts, diagonal and involution counts, mixed centralizers, ambient tori, nonsplit multiplicity bounds, fixed detection, and `Split.constituent_density` |
| [`ProbeZeta.lean`](ProbeZeta.lean) | Fejér and vertical kernels, logarithmic jets, additive probes, von Mangoldt grouping, Euler bounds, Dirichlet log series, and Gamma shifts |
| [`PoissonLimit.lean`](PoissonLimit.lean) | Probe zeta upper bounds, jet series, tapering, shift estimates, horizontal increments, Poisson kernel comparison, local limit, and double-logarithm resolution |
| [`CriticalOrders.lean`](CriticalOrders.lean) | Local mass, window bounds, short intervals, Fourier truncation, mean-square energy, spaced selection, abundance, and `Split.frequent_constituent` |
| [`OrbitOrders.lean`](OrbitOrders.lean) | Binary Frobenius powers, character mass algebra, orbit density, principal-series bounds, product characters, signed tuples, torus orbits, `Split.field_orders`, and `Wreath.permutation_orders` |
| [`Tetrahedral.lean`](Tetrahedral.lean) | Trace-zero conjugacy, double cosets, projective dihedral and tetrahedral subgroups, axis orbits, exceptional orbits, generation, primitive extensions, and maximal tetrahedral stabilizers |
| [`ProjectiveSpecialOrders.lean`](ProjectiveSpecialOrders.lean) | Maximal dihedral fixed fields, odd permutation characters, refined toral estimates, regular actions, tetrahedral refinements, `Odd.frequent_irreducible`, `Odd.regular_orders`, `Odd.dihedral_fixed_orders`, and `Odd.tetrahedral_orders` |
| [`ProjectiveTrace.lean`](ProjectiveTrace.lean) | Projective affine subgroups, trace fibers, norm-one tori, trace classes and averages, projective square map, commutative complements, tetrahedral rotation, reflections, and affine orders |
| [`ProjectiveZeros.lean`](ProjectiveZeros.lean) | Even maximum degrees, affine induction, projective sums, nonsplit frame, Frobenius-Schur indicator, maximum irreducible degrees, `Odd.projective_square`, and `Odd.projective_ternary` |
| [`Solution.lean`](Solution.lean) | Top-level assembly proving all headline claims in `Statement.lean` |

## Statement and solution

The headline claims are specified in [`Statement.lean`](Statement.lean) and proved in [`Solution.lean`](Solution.lean).

```sh
lake build TruthMines.Results.ZetaMultiplicity.Solution
```
