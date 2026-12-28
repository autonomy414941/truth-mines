# Sums of three powerful numbers in the spherical range

For integers $p,q,r\ge 2$, write

$$\Delta=\frac1p+\frac1q+\frac1r-1.$$

Let $N_{p,q,r}(B)$ count ordered positive integer triples $u+v=w\le B$
with $\gcd(u,v)=1$ in which $u,v,w$ are respectively $p$-, $q$- and
$r$-full. An integer is $p$-full if every prime divisor has exponent at
least $p$. This includes 1.

[Asymptotic](Asymptotic.lean) proves that whenever $\Delta>0$ there
are $C>0$ and $\delta>0$ depending only on the ordered signature with

$$N_{p,q,r}(B)=C B^\Delta+O_{p,q,r}(B^{\Delta-\delta}).$$

`SphericalPoints.power_saving` gives the error bound for all real
$B\ge1$. `SphericalPoints.asymptotic` gives the limit. The only hypotheses
are the three lower bounds on the exponents and $\Delta>0$.
[Campana](Campana.lean) defines the count.

This settles the order and existence of a positive leading asymptotic
throughout the log-Fano range of
[Browning and Verzobio, (1.1) and pp. 1–3](https://arxiv.org/pdf/2608.24512#page=1).
The new cases are all permutations of $(2,3,3)$, $(2,3,4)$, $(2,3,5)$
and the cases of $(2,2,k)$ with $k>2$ on a summand. For instance, the
exponent for $(2,3,5)$ is $1/30$.
[DihedralPoints](../DihedralPoints/README.md) treats the $k$-full sum
with an explicit saving. [SquarefulTriples](../../SquarefulTriples/README.md)
identifies the predicted local factors and a secondary term for $(2,2,2)$.
Here the constant is a convergent sum of densities. Identifying that sum
with any separate conjectural formula is outside the result.

## Why fixed coefficients matter

Each entry has a unique factorization $a x^p$ with every nonzero prime
exponent of $a$ strictly between $p$ and $2p$. By [Strata](Strata.lean),
a fixed label $(a,b,c)$ leads to

$$a x^p+b y^q=c z^r,\qquad \gcd(a x^p,b y^q)=1.$$

[Arango-Piñeros](https://arxiv.org/abs/2508.13093) counts primitive
solutions of a spherical generalized Fermat equation for fixed coefficients,
using primitivity of $(x,y,z)$. Here we need primitivity of the weighted
entries and control as the coefficients grow. Put $m=2/\Delta$,
$(p_1,p_2,p_3)=(p,q,r)$ and $n_i=m/p_i$. These integers satisfy
$\sum n_i=m+2$. At height $B=X^m$ the estimate used here is

$$N_{a,b,c}(X^m)=c_{a,b,c}X^2+O\big((2+abc)^d X^{3/2}\big).$$

[EquationCount](EquationCount.lean) proves a single exponent $d$ works
uniformly in the coefficients. The proof constructs its own binary forms,
controls the size of their coefficients and counts with exact multiplicities.

## Constructing and reducing the forms

1. Write $A=(a,b,-c)$ and $x=(x_1,x_2,x_3)$ for the positive roots.
   Choose an integral tangent $y$ with
   $x_j y_k-x_k y_j=A_i x_i^{p_i-1}$ cyclically.
   [System](System.lean) and [Universal](Universal.lean) work first with
   independent symbols $L_i$ and the derivation
   $D L_i=-L_i^2-(n_i-1)(L_j-L_i)(L_k-L_i)$.
   Solve $(\partial_t-D)P_i=n_i L_i P_i$, $P_i(0)=1$.
   [Rows](Rows.lean) and [Table](Table.lean) prove termination at degree
   at most $n_i$ in the exceptional cases by integer recurrences evaluated
   in the kernel. [Dihedral](Dihedral.lean) handles unbounded degrees.
2. Products add the weights in this differential equation and ordinary
   differentiation preserves them. Uniqueness from the constant term gives
   the Jacobian and Hessian identities of [Identities](Identities.lean).
   [Seed](Seed.lean) specializes $L_i=y_i/x_i$ and multiplies $P_i$ by
   $x_i$, giving forms $F_i$ of degrees $n_i$ after homogenization.
   For instance, in one affine coordinate we obtain
   $F_j F'_k/n_k-F_k F'_j/n_j=A_i F_i^{p_i-1}$.
   [Integral](Integral.lean) bounds denominators in terms of the signature
   alone. The key input is coprimality in the coefficient recurrences.
3. [Reduction](Reduction.lean) takes a primitive integer vector minimizing
   $(\max_i |A_i|\,|F_i(v)|^{p_i})^{1/m}$ among nonzero integral vectors.
   It completes the vector to an oriented basis and rounds the shear
   that flattens the derivative of a dominant coordinate.
   The identities control higher coefficients in the normalized basis.
   Minimality bounds the scale, giving the polynomial bounds in
   [ReducedSize](ReducedSize.lean).
4. [Lifts](Lifts.lean) shows that two lifts of a primitive solution lie
   in the same integral change-of-basis orbit. [Stabilizer](Stabilizer.lean)
   and [OrbitCount](OrbitCount.lean) weight each representative by the
   reciprocal of its lift multiplicity when it has a point.
   [BasePoint](BasePoint.lean) and [Resultant](Resultant.lean) exclude
   common projective zeros. This controls the primes at which primitivity
   can fail. The remaining conditions on a primitive parameter consist
   of congruences and a bounded real domain. [ResidueSum](ResidueSum.lean)
   combines the primitive lattice counts, with positive density whenever
   the label has a point.

## Summing the labels

Set $W=abc$, $k=\max(p,q,r)$ and $\rho=1/(k(k+1))$.
[Ratio](Ratio.lean) proves that $W\ge D>0$ implies

$$\frac{\operatorname{rad}(uvw)}{w}\le B^\Delta D^{-\rho}.$$

The [uniform abc ratio estimate](../../Core/NumberTheory/AbcCounting/RatioCount.lean) bounds this
whole tail by $O_\epsilon(B^{\Delta+\epsilon}D^{-\rho})$. At parameter
$T\ge1$ choose $X=T^{2(d+4)}$. Summing the normalized small-label errors
over $W\le T$ costs at most $3^d/T$ since there are at most $T^3$ labels.
[Distribution](Distribution.lean) compares counts at auxiliary heights
to bound the sum of absolute normalized errors by $O(T^{-\rho/2})$.
At $T=1$ the count vanishes, which proves convergence of the density
series. [Total](Total.lean) then returns to height $B$.

[Classification](Classification.lean) covers every ordering. Positivity
uses [Witness](Witness.lean). The exceptional signatures need just
$169+343=512$, $49+32=81$, $8+1=9$ and their swaps. For a $k$-full
summand use the Pythagorean triple from $(2^k,1)$. For a $k$-full sum
use the positive dihedral asymptotic.
