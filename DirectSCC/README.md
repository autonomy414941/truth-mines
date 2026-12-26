# Testing the weighted SCC statement on a single development

The claim remains open. The calculations below are a research checkpoint for the full weighted vacuum problem. They do not establish a new result for submission. The Lean source is backed up on the fork in `scc-direct-global-6d23`. The small files in `DirectSCC` are exploratory.

## Precise logical reduction

`Anchor.lean` is the verbatim statement from `scc-flagship-statement`, commit `8627e2d1dccb45e46c94336a9bc404d2cbb2cd48`, saved as an importable module. No change of the data topology, the extension class or the universes is used.

1. `Native`, `Normal`, `Compare` and `Onto` compare the two notions of maximality. The universal property in the statement includes smoothness, metric and cone preservation, and pointwise fixing of the slice. It omits the derivative on the normal and smoothness of the inverse. The marked tangent and normal span by the dimension split and spacelikeness. Orthogonality and time orientation therefore determine the missing derivative. If a comparison out of a core maximal development missed a point, it would furnish a proper continuous extension with smooth target metric. The existing pullback chart lemma gives its smooth local inverse. Core maximality then forces surjectivity.
2. `Transport` composes with the onto comparison. Negative pairings pass through the intermediate observer by the index-one inequality. This transports the smooth timelike exit without choosing an orientation on the extension. The target metric and its distributional derivatives stay unchanged.
3. `Canonical` uses the library Choquet–Bruhat–Geroch theorem in the stipulated universe and proves existence for every datum. For any one selected maximal development the forbidden extension is equivalent to failure of the full pointwise condition, including the quantifier over all maximal developments. The weighted conjecture is equivalent to finding a dense G-delta disjoint from the bad set on each allowed spatial manifold. No Baire or separability assertion about the data space is required for this equivalence.
4. `Graph`, `Collar` and `Goal` give a sufficient test contained entirely in the smooth spacetime. A genuine exit yields an atlas chart covering an open strip of positive width below a 2-Lipschitz graph. Approaching any point of the top within the strip takes the inverse chart out of every compact subset. Its time coordinate vector is future oriented. The matrix of the original metric agrees there with a continuous matrix on the closed strip, within 1/500 componentwise of Minkowski and equal to it at the origin. Each of the 64 classical coordinate derivatives is in L² on the **whole** strip. This uses the legacy first-exit graph theorem and weak derivative uniqueness on the smooth side. No symmetry or interior ansatz is imposed.
5. `Trace`, `Runout` and `Tests` also keep track of the original exit. Its lift escapes compact sets and has limiting negative squared speed. For any optical patch reached at its central label the full admissibility assumptions, including tangential, cross and focusing estimates, of [#1762](https://github.com/tomato414941/truth-mines/pull/1762) force finite patch energy on the central slice.

## Remaining step

One needs to avoid actual extensions on a dense G-delta. It would suffice to avoid all the intrinsic collars in item 4. The latter implies the required conclusion in Lean. No category estimate, converse gluing theorem, or reduction to a specific kind of null face is asserted here. Pointwise genericity of initial jets has no direct implication for a bound on the full strip at the moving endpoint.

## Reproduction

With the sources from #1762 present, build the imports of `Anchor.lean`, `TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment` and `TruthMines.Results.NullFaceAttachment.Solution`. Run `lake env bash DirectSCC/check.sh` from the root. This checks the statement and thirteen proof modules and prints the dependencies on axioms for the primary reductions. The checks use only `propext`, `Classical.choice` and `Quot.sound`.
