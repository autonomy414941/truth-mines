# First Chow class of a line bundle

On an integral Noetherian scheme equipped with a cycle dimension function,
`lineBundleChowClass` takes an actual locally free rank-one object of
`Scheme.Modules` to the integral Chow group one degree below the generic
point. Its construction uses the divisor of a rational frame; changing that
frame adds a principal divisor. The trivial bundle has class zero. Module
isomorphisms preserve the class, and the existing HKR sheaf tensor adds
classes. These are statements in Chow groups, not the pro-étale cohomology
groups of [LineBundleChern.md](LineBundleChern.md).

* [The zero-locus formula](LineBundleZeroFundamental.lean):
  `lineBundleChowClass_eq_closedChowPush` computes the class from any
  nonzero global section. It takes the fundamental cycle **on the closed
  zero scheme itself** and applies the existing closed-immersion Chow
  pushforward. The ideal is obtained by gluing local principal ideals,
  independently of the chosen atlas. Its multiplicities are local-ring
  quotient lengths: replacing the zero scheme by its reduction would give
  a different answer in general.
* [Flat naturality](LineBundleChowFlatNaturality.lean):
  `lineBundleChowClass_flat` proves the flat pullback formula for integral
  Noetherian schemes locally of finite type over a field and a flat
  finite-type morphism of pure relative dimension. The geometric
  pullback is Mathlib's actual scheme-module pullback. The cycle pullback
  uses scheme-theoretic fibre lengths and the native residue-field
  transcendence-degree gradings.
* The divisors themselves agree up to a single global principal factor
  for a map carrying the generic point to the generic point:
  `pullCartierDivisor_frame`. No flatness is required for this comparison
  of rational equations.

This provides the codimension-one source for comparing algebraic and
cohomological cycle classes. It does not construct the cycle-class map,
the Chern operator on arbitrary Chow groups, or the internal product.

Classical references: Stacks Project, [42.24.1 (02SJ)](https://stacks.math.columbia.edu/tag/02SJ),
[42.24.2 (02SK)](https://stacks.math.columbia.edu/tag/02SK),
[42.24.3 (02SM)](https://stacks.math.columbia.edu/tag/02SM), and
[31.28.5 (02SL)](https://stacks.math.columbia.edu/tag/02SL).
