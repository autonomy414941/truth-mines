# Integral weight-two Manin symbols

Foundation track: [Core/README.md](../../../README.md) (formerly `elliptic-iwasawa`). The main
result is the weight-two, integer-coefficient case of the classical Manin
presentation, including the subgroup relations, on Mathlib's actual cusp
points and representation coinvariants.

For $P=\operatorname{PSL}_2(\mathbb Z)$ and any subgroup $\Gamma\le P$,
the source is the free integer module on oriented unimodular edges
$[g]$, modulo
$$
[g]+[gS],\qquad [g]+[gR]+[gR^2],\qquad [\gamma g]-[g],
\quad R=ST,\ \gamma\in\Gamma .
$$
The target consists of $\Gamma$-coinvariants of degree-zero integral
divisors on Mathlib's real parabolic cusp points. No torsion is removed
on either side. The equivalence maps $[g]$ to the class of
$[g0]-[g\infty]$. It specializes to the projective image of
$\Gamma_0(N)$ at every level.

## Proof and scope

- ManinRelations.lean proves $P\simeq C_2*C_3$ using Mathlib's existing
  free product and its ping-pong lemma. The action on the real projective
  line is the descent of Mathlib's matrix action. It then integrates any
  edge values satisfying the two cyclic relations to a unique potential
  normalized at infinity. For example, an edge function $e$ gives the
  two permutations $(v,g)\mapsto(v+e(g),gS)$ and
  $(v,g)\mapsto(v+e(g),gR)$. The relations make their squares or cubes
  the identity; moving by $T=S^{-1}R$ fixes the first coordinate. This
  gives well-defined potential values on the cusp points. Left
  $\Gamma$-invariance makes the potential equivariant up to a constant.
- WeightTwo.lean uses that potential to construct the inverse to the
  oriented-boundary map into Mathlib's Representation.Coinvariants.
  The cusp action reuses Representation.ofMulAction. The generator
  calculation and the spanning normalized divisors prove that the maps
  are inverse.

[Wiese, *On modular symbols and the cohomology of Hecke triangle
surfaces*, Proposition 3.4 and Theorem 3.5(1)](https://arxiv.org/pdf/math/0511113#page=8)
give the classical source. Theorem 3.5(1) is stated for finite-index
subgroups; for an arbitrary subgroup the same presentation follows by
taking coinvariants of the universal presentation of Proposition 3.4.
This formalization uses integral trivial coefficients, the orientation
from $g\infty$ to $g0$, and the cyclic generators $S$ and $ST$.
See also [Conrad, *SL₂(Z)*,
Theorem C.1](https://kconrad.math.uconn.edu/blurbs/grouptheory/SL%282%2CZ%29.pdf#page=18)
for the free-product presentation.

This is a Foundation formalization, not a new mathematical result. It
does not claim higher-weight coefficient systems, modularity, or an
elliptic-curve L-function theorem. The integral representative formula
`maninCuspAt_integral_val` uses the same real matrix action as the
[cusp classification and width module](https://github.com/tomato414941/truth-mines/blob/main/TruthMines/Core/NumberTheory/EllipticArithmetic/ModularCurves/Gamma0Cusps.lean).
For a positive Hecke level, its `gamma0CuspOrbitOfPoint` sends these
individual endpoints to the actual Gamma0 cusp orbits. The modular-symbol
boundary and arithmetic modules remain separate, as agreed in #1003.

## The unramified weight-two Hecke action

[UnramifiedHecke.lean](UnramifiedHecke.lean) constructs the actual
integer-linear Hecke endomorphisms $T_p$ and $T_{p^2}$ on the
weight-two coinvariants for $\Gamma_0(N)$ when $p$ is prime to the
level. The two cusp-edge computation theorems use the usual
upper-triangular matrices of determinants $p$ and $p^2$ on the actual
cusp points. They apply to every oriented cusp edge, not just Manin
generators. Both sides retain torsion.

The determinant-$p$ matrices are indexed by their distinct kernel
lines after reduction modulo $p$. Right multiplication by a level
matrix permutes these lines. Matching a kernel gives an integral
determinant-one refactorization by dividing the product with an
adjugate by $p$; coprimality with $N$ preserves the lower-left
divisibility. This supplies the finite-sum invariance needed for
Mathlib coinvariants.

The square operator uses the **full** determinant-$p^2$ family:
$\operatorname{diag}(p^2,1)$, the $p$ matrices with diagonal $(p,p)$, and
the $p^2$ matrices with diagonal $(1,p^2)$. The middle matrix with upper
entry zero is $pI$, so there are $1+p+p^2$ terms. The single primitive double coset omits $pI$ and instead
has $p+p^2$ terms and correction $p+1$. In [Stein's Lemma 1.28](https://www.wstein.org/books/modform/modform/modular_symbols.html#general-definition-of-hecke-operators)
the factors $\sigma_a$ lie in $\Gamma_0(N)$, so dropping them does not
change any term in these $\Gamma_0(N)$ coinvariants.

The exported `weightTwoCuspEdge_eq_mk` and
`weightTwoGamma0ManinEquiv_edge` connect the edge input to the quotient and
the Manin generators. `primeHeckeCusp_val` and
`primeSquareHeckeCusp_val` give the affine formulas on actual cusp
values, fixing the point at infinity, without unfolding the internal
matrix action.

In the two successive actions of $T_p$, the upper-triangular products
split into the three families of determinant-$p^2$ representatives
and $p$ additional scalar multiples of integral translations.
Reindexing the two upper-triangular digits by their base-$p$ value
accounts for the $p^2$ representatives without multiplicity. The
translations are in $\Gamma_0(N)$, and the scalar factors act
trivially on the cusps. Thus the integral relation is
$T_p^2 = T_{p^2} + p\,\mathrm{id}$.

For the classical matrix action, see Stein,
[*Modular Forms: A Computational Approach*, “Hecke Operators on Modular Symbols”](https://www.wstein.org/books/modform/modform/weight_two.html#hecke-operators-on-modular-symbols)
and [“General Definition of Hecke Operators”](https://www.wstein.org/books/modform/modform/modular_symbols.html#general-definition-of-hecke-operators).
No higher-weight action, ramified relation, or pairing with cusp forms
is asserted here.

## All unramified determinants and the prime-power recurrence

[HeckeCuspMatrix.lean](HeckeCuspMatrix.lean) supplies the shared matrix
action on actual cusps and degree-zero cusp divisors, including the
identities for matrix multiplication, integral level matrices, and
nonzero scalar multiples. No new cusp, divisor, or modular-symbol
type is introduced by the refactoring.

[UnramifiedHeckePowers.lean](UnramifiedHeckePowers.lean) constructs
$T_n$ for $n>0$ with $\gcd(n,N)=1$. It uses exactly the normalized
left representatives $\left(\begin{smallmatrix}n/d&b\\0&d\end{smallmatrix}\right)$,
where $d\mid n$ and $0\le b<d$. The exported Hermite normal-form
theorem identifies a unique label for every determinant-$n$ integral
matrix with lower-left entry divisible by $N$. Right multiplication
by $\Gamma_0(N)$ permutes these labels. The edge formula acts on both
actual cusp endpoints and preserves the same integral coinvariants.

At a prime $p\nmid N$, write the determinant-$p^{r+1}$ representatives
with diagonal $(p^{r+1-j},p^j)$. The upper representatives of $T_p$
increase $j$ by one and combine the two upper entries as base-$p$
digits. The diagonal representative fills the missing $j=0$ term.
On every other layer the diagonal product instead equals $p$ times a
lower-determinant representative preceded by an integral translation.
The scalar and translation act trivially after projection, and each
lower-determinant representative occurs $p$ times. This gives
$T_pT_{p^{r+1}}=T_{p^{r+2}}+pT_{p^r}$ for every $r\ge0$.

The determinant-one action is the identity. The determinant-prime and
determinant-prime-square actions agree with the existing operators on
the same integral module. See [Stein, Lemma 1.28](https://www.wstein.org/books/modform/modform/modular_symbols.html#general-definition-of-hecke-operators)
for the representatives and [Stein, *Explicit Approaches to Modular
Abelian Varieties*, §2.4.1](https://wstein.org/papers/thesis/stein-thesis.pdf#page=34)
for the classical recurrence. The latter reference formulates its
module using a torsion-free quotient; the matrix proof here establishes
the identity before taking such a quotient. This section does not
assert ramified relations.

### Coprime products

[UnramifiedHeckeProducts.lean](UnramifiedHeckeProducts.lean) proves
$T_mT_n=T_{mn}$ when $m,n$ are positive, prime to the level, and
relatively prime to each other. Each lower diagonal of the product
has a unique pair of divisor factors. In a fixed pair, the upper
entries $b,c$ map bijectively to the residue of
$(m/d)c+be$ modulo $de$. Reducing modulo $e$ first determines $c$;
the remaining congruence modulo $d$ gives $b$. A left integral
translation subtracts the excess multiple of $de$, so it does not
change the term in the coinvariants. Thus each determinant-$mn$
representative contributes once on the actual integral module.

See [Stein, §2.4.1](https://wstein.org/papers/thesis/stein-thesis.pdf#page=34).

### Full unramified multiplication

[UnramifiedHeckeAlgebra.lean](UnramifiedHeckeAlgebra.lean) proves
the product law on the integral weight-two symbols for all positive
indices prime to the level:
$$
T_mT_n=\sum_{d\mid \gcd(m,n)}d\,T_{mn/d^2}.
$$
In particular, these endomorphisms commute, without inverting any
integer or removing torsion. The same-prime calculation is an induction
using the established prime-power recurrence. The general calculation
decomposes $mn$ into coprime prime-power blocks and factors the divisor
sum across those blocks using the established coprime product law.

The modular-form version is [Voight, *Quaternion Algebras*,
Proposition 40.5.10](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_40);
the relevant modular-symbol operators and local relations are in
[Stein, §§2.4.1–2.4.2](https://wstein.org/papers/thesis/stein-thesis.pdf#page=34).
Stein states those relations on a torsion-free quotient. The established
Core matrix proofs hold before removing torsion, which is why the full
relation here holds on the integral coinvariants themselves.
This does not assert ramified relations, a newform theorem, or modularity.

For example, at any level coprime to $6$ the common divisors of $12$ and
$18$ are $1,2,3,6$, and the formula gives
$T_{12}T_{18}=T_{216}+2T_{54}+3T_{24}+6T_6$.

## Cuspidal boundary and cusp-orbit Hecke action

[CuspidalBoundary.lean](CuspidalBoundary.lean) uses the actual
Gamma0 cusp-orbit quotient to define the integral boundary of an
oriented edge as its terminal cusp minus its initial cusp.
The boundary is onto the degree-zero cusp-orbit divisors, and its
kernel defines the cuspidal symbol module. It is equivariant for
every unramified Hecke operator, so the operators restrict to
cuspidal symbols. The symbol modules retain their integral torsion.
For a bare use of the shared degree map with no ambient type, specify
its domain of support explicitly, for example with
`cuspDegree (α := ManinCusps)`.

On the full cusp-orbit divisors, a cusp labelled by a divisor $d$ of
$N$ and a unit $u$ modulo $t=\gcd(d,N/d)$ satisfies
$$
T_n[d,u]=\sum_{r\mid n}r[d,r^2n^{-1}u]
\qquad (n>0,\ \gcd(n,N)=1).
$$
In a normalized upper-triangular matrix with lower diagonal $e$,
reduce the transformed fraction by its content $g$.
The denominator layer remains $d$. The numerator label is multiplied
by $n/g^2$, interpreted using units modulo $t$. For fixed $e$ and
$g\mid e$, the upper entries producing this content occur
$\varphi(e/g)$ times. Summing these multiplicities over $e\mid n$
gives $n/g=r$. This includes the case $t=1$.

For example, at $N=25$ the layer $d=5$ has labels in $(\mathbb Z/5)^\times$.
On $[5,1]$, the prime index $2$ gives $2[5,2]+[5,3]$.
The composite index $4$ gives $5[5,4]+2[5,1]$, with the summands for
$r=1$ and $r=4$ combining at the same label.

For the weight-two boundary and its cuspidal kernel, see
[Stein, *Modular Forms: A Computational Approach*, “Computing the
Boundary Map”](https://wstein.org/books/modform/modform/weight_two.html#computing-the-boundary-map).
Stein takes the torsion-free quotient of the ambient symbol module.
Our boundary target is torsion-free, so every ambient torsion class
lies in the displayed kernel. Consequently, the induced boundary after
quotienting the ambient torsion has kernel equal to this kernel modulo
that torsion, which explains the difference in convention. The Lean
statements here are for the integral coinvariants before that quotient.
For the prime cusp action, including the order of the coefficient and
inverse-label term, see [Orton, Lemma 7.1](https://doi.org/10.4153/CJM-2004-018-4).
The full determinant formula follows by using the existing normalized
representatives instead of restricting to prime determinants.
No assertion here concerns ramified operators, analytic continuation,
or comparison to singular homology after removing torsion.

## Ramified prime Hecke operators

[RamifiedHecke.lean](RamifiedHecke.lean) constructs the classical ramified
prime operator `weightTwoUp` ($U_p$) on the integral weight-two modular-symbol
coinvariants at any level $N$ divisible by a prime $p$, using only the $p$
upper-triangular prime representatives `primeHeckeMatrix p (some u)`. It proves
the right-permutation refactorization modulo $\Gamma_0(N)$
(`ramifiedUpper_perm`, `ramifiedUpper_right_perm`), uniqueness and exhaustiveness
of coset representatives (`ramifiedUpper_index_unique`,
`ramifiedUpper_rightTranslate`, `ramifiedUpper_representative_existsUnique`),
and the edge action (`weightTwoUp_apply_mk`, `weightTwoUp_edge`) without
inverting any integer or quotienting torsion. See Stein, *Modular Forms: A
Computational Approach*, §§2.4, 8.3.
