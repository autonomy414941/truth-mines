# Chern–Weil theory of smooth idempotents

This Foundation module proves the idempotent presentation of the complex
de Rham Chern character on a finite-dimensional real smooth manifold
without boundary. A smooth idempotent matrix `p` has the closed
representatives

\[
\operatorname{ch}_n(p)
  = \left[\frac{\operatorname{Tr}(p\,(dp)^{2n})}{n!\,(2\pi i)^n}\right]
  \in H^{2n}_{\mathrm{dR}}(M;\mathbb C).
\]

The coefficient follows [Karoubi, *Lectures on K-theory*, Lecture 1,
PDF p. 4](https://webusers.imj-prg.fr/~max.karoubi/Publications/71.pdf#page=4).
See also [Khalkhali, *Basic Noncommutative Geometry*, §4.1,
pp. 162–164](https://www.math.uwo.ca/faculty/khalkhali/files/BNCG_1sted.pdf#page=176)
for the Grassmann connection of an idempotent and
[Melrose, *K-theory*, Lecture 20, (L20.30)](https://math.mit.edu/~rbm/18.157-F05-Chapter20.pdf#page=5)
for the tensor-product identity. Applied to the same curvature matrix
`F`, Melrose's factor `i/(2π)` and Karoubi's `1/(2π i)` differ by a minus
sign, hence the two scalar normalizations differ by `(-1)^n` in degree
`2n`. The Lean representative uses Karoubi's normalization.

## Verified scope

- [ProjectorChern.lean](ProjectorChern.lean) constructs the normalized
  closed representatives in the actual quotient of closed forms by
  exact forms.
- [ProjectorHomotopy.lean](ProjectorHomotopy.lean) proves additivity
  under block sum, invariance under polynomial idempotent homotopy,
  and invariance under algebraic equivalence of smooth idempotents.
  Algebraic equivalence is witnessed by rectangular smooth matrices
  with products equal to the respective idempotents. The finite
  polynomial cylinder makes transgression a genuine exterior
  coboundary without any analytic integration assumptions.
- [TensorCurvature.lean](TensorCurvature.lean) proves the curvature
  formula and the Chern-character convolution in every degree:
  `ch_n(p ⊗ q) = Σ_(a+b=n) ch_a(p) ∪ ch_b(q)`. The product on the
  right is the genuine de Rham cup product, not a model on a fixed
  vector space or on an algebra of invariant torus forms.
- [DeRhamCup.lean](DeRhamCup.lean) supplies the associativity, graded
  commutativity and constant unit laws of this cup product, for the
  track's subsequent graded-ring interface.

Forms use Mathlib tangent spaces, manifold derivatives, and continuous
alternating maps. The new modules use the same covector product as the
existing Hodge development; in particular
[ComplexTori/ExteriorShuffle.lean](../ComplexTori/ExteriorShuffle.lean)
now imports the shared shuffle construction in
[CovectorShuffle.lean](../CovectorShuffle.lean). The forms have complex
values, but this PR builds their closed and exact submodules and
quotient over the underlying real scalars. Sharing the covector algebra
does not yet compare this quotient to the complex-linear torus
cohomology interface.

This scope does not construct a projector presentation of every smooth
complex vector bundle, implement the Grothendieck ring, or identify
de Rham and rational or singular cohomology. It concerns the full
unrestricted degreewise character of **smooth idempotents**, not these
further comparison or existence theorems.

## Related mechanization

The [XuGo projection Chern–Weil family](https://github.com/euc-ai/xugo/tree/1f568911d77e/library/proofs/manifold/chern_weil)
contains the related Chern isomorphism, direct-sum, and tensor theorems.
Its documented character uses real parts of complex traces (with its
own curvature sign) in XuGo's model and kernel. The result here makes
no first-formalization claim: it supplies the complex-coefficient
statements, formal polynomial transgression, and Mathlib/Core-native
differential forms and cup product in Lean.
