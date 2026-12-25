# Principal-congruence Shintani norm

This completes the principal-congruence case of
[Scholze, *The Langlands–Kottwitz Approach for Some Simple Shimura Varieties*, Proposition 2.1](https://www.math.uni-bonn.de/people/scholze/GLn.pdf#page=5)
for the actual completions at unramified finite places of Galois extensions of
number fields. In Scholze's notation the case is
$M=M_n(\mathcal O_v)$ and $I=\mathfrak m_v^mM$, for each $m>0$.
The result is independent of the residue characteristic and of divisibility
of the extension degree by that characteristic.

For $R_m=\mathcal O_v/\mathfrak m_v^m$ and
$S_m=\mathcal O_w/\mathfrak m_w^m$, the ordered arithmetic Frobenius
product matches twisted conjugacy classes in $\mathrm{GL}_n(S_m)$
bijectively with ordinary conjugacy classes in $\mathrm{GL}_n(R_m)$.
The map is characterized by ordinary conjugacy of the norm and the scalar
extension of its base representative, not just equality of characteristic
polynomials. It identifies the stabilizers up to group isomorphism,
preserves the normalized counting weights, and commutes with reduction to
every shallower positive level.

- `principalCongruenceNorm`: the class equivalence on the actual groups.
- `principalCongruenceNorm_eq_mk_iff`: its intrinsic characterization.
- `principalCongruenceNorm_matching`: stabilizer isomorphism and weights.
- `principalCongruenceNorm_reduce`: the square under change of depth.
- `integralPrincipalQuotientEquiv`: the identification with the native
  finite-place integral group modulo the kernel of its reduction map.

The completed place action is `Place.mapAlgebra` and arithmetic
Frobenius acts on the native residue field. An equivariant integral normal
basis passes to every quotient, giving the fixed ring and a trace-one
element. The norm-root construction, the finite-level step corresponding
to Lemma 2.2, works in the formal monic characteristic-polynomial algebra.
The residual norm-one equation lifts through the nilpotent kernel by a
trace-one sum. Counting kernel and image gives the surjectivity of the
unit norm, and Cayley–Hamilton evaluates a root as a polynomial in the base
matrix. This polynomial commutes with the whole centralizer at that level,
including elements that need not lift to the integral centralizer.
Conjugacy descends along the finite free scalar change by the existing
polynomial-module cancellation argument. Matching normalized class
weights exhausts the twisted classes.

[Examples.lean](Examples.lean) checks a quadratic principal-unit norm
modulo four: the norm of $1+2t$ is $-1$ in
$(\mathbb Z/4)[t]/(t^2+t+1)$, including this case where the residue
characteristic divides the extension degree.

The [depth-one Shintani result](../FinitePlaceNorm.lean) already works on
the genuine residue groups. External Lean results include
[finite-algebra Hilbert 90](https://andrewodesky.com/rh/lean/UpperTheory.ConvolutionTheory.D.h90/)
and an
[integral norm root commuting with the centralizer](https://andrewodesky.com/rh/lean/UpperTheory.Gal.InertialTypesAlt.L.goodDelta/).
Those are not new claims here. The latter constructs a root over local-field
integer rings, while the interface here is the finite-quotient class
classification, exact class weights, and compatibility of these
classifications at all positive depths. The external
[twisted-conjugacy criterion](https://andrewodesky.com/rh/s/w1-twisted-norm-conjugacy.html)
uses a separable characteristic polynomial over fields. No such restriction
is imposed here.

This is the finite class and weight input for cyclic local base change.
It does not claim general parahoric quotients, an orbital-integral transfer
identity, or global automorphic induction or descent.
