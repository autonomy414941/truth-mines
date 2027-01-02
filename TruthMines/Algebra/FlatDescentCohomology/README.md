# Faithfully Flat Descent Cohomology (Amitsur Complex with Module Coefficients)

## Overview

Formalizes the generic additive-adjunction unit complex with counit contracting homotopy and
[Stacks Project, Lemma 59.16.4 (tag 03OA)](https://stacks.math.columbia.edu/tag/03OA) /
[Lemma 35.3.6 (tag 023M)](https://stacks.math.columbia.edu/tag/023M): for any faithfully flat
commutative ring homomorphism `f : R →+* A` and any `R`-module `M`, the augmented unit-insertion
cochain complex formed from iterated scalar extension and restriction is exact in every degree,
while the unaugmented Amitsur cochain complex starting at `A ⊗[R] M` in degree zero is exact in
every positive degree, has vanishing cohomology in all positive degrees, and has degree-zero
cohomology canonically isomorphic to `M` via the augmentation `M ⟶ A ⊗[R] M`.

## Claims (`Statement.lean` / `Theorem.lean`)

- `additive_adjunction_unit_complex`: for any additive adjunction `adj : F ⊣ G` between preadditive
  categories `C` and `D` and any object `M : C`, proves unit-shift naturality, `d_n ≫ d_{n+1} = 0`
  and the native `augmentedComplex`, the alternating coface sum formula, and the counit
  `contraction` homotopy identities in full universe polymorphism `.{u, v, u', v'}`.
- `moduleDifferential_coface_structure`: establishes the explicit tensor-unit insertion action of
  `moduleFace` (`1 ⊗ₜ m` at index `0` and `a ⊗ₜ moduleFace n i m` at successor indices), the
  alternating-sum formula `moduleDifferential f M n = ∑ i, (-1)^i • moduleFace f M n i`, and the
  cochain identity `moduleDifferential f M n ≫ moduleDifferential f M (n + 1) = 0`.
- `faithfullyFlat_augmented_exact`: proves injectivity of the augmentation `M ⟶ A ⊗[R] M`,
  pairwise `Function.Exact` for `(moduleDifferential f M n, moduleDifferential f M (n + 1))`, and
  `ExactAt n` in every degree `n : ℕ` for the native augmented cochain complex
  `moduleAugmentedAmitsur`.
- `faithfullyFlat_cohomology`: proves positive-degree exactness `ExactAt (n + 1)`, vanishing
  positive-degree cohomology `IsZero (K.homology (n + 1))`, and the canonical degree-zero
  cohomology isomorphism `e : M ≅ K.homology 0` compatible with the augmentation through `cycles 0`
  (`iCycles 0` and `homologyπ 0`) for the unaugmented complex `moduleAmitsurComplex`.

## Files

- `Statement.lean`: transparent coface, differential, counit contraction, and cochain-complex
  definitions together with the four propositions under `Claim.*`.
- `Proof/CounitContraction.lean`: counit contracting homotopy after scalar extension and faithfully
  flat reflection of exactness and cohomology.
- `Theorem.lean`: public theorem gateway exporting `additive_adjunction_unit_complex`,
  `moduleDifferential_coface_structure`, `faithfullyFlat_augmented_exact`, and
  `faithfullyFlat_cohomology`.
