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
does not claim higher-weight coefficient systems, Hecke operators,
modularity, or an elliptic-curve L-function theorem. The integral representative formula
`maninCuspAt_integral_val` uses the same real matrix action as the
[cusp classification and width module](https://github.com/tomato414941/truth-mines/blob/main/TruthMines/Core/NumberTheory/EllipticArithmetic/ModularCurves/Gamma0Cusps.lean).
For a positive Hecke level, its `gamma0CuspOrbitOfPoint` sends these
individual endpoints to the actual Gamma0 cusp orbits. The modular-symbol
boundary and arithmetic modules remain separate, as agreed in #1003.
