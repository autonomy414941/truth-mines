# Integral weight-two Manin symbols

Foundation track: [elliptic-iwasawa](../../../FOUNDATIONS.md). The main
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
