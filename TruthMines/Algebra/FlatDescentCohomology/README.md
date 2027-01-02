# Faithfully Flat Descent Cohomology (Amitsur Complex with Module Coefficients)

## Overview

Formalizes [Stacks Project, Lemma 59.16.4 (tag 03OA)](https://stacks.math.columbia.edu/tag/03OA):
for any faithfully flat commutative ring homomorphism `f : R →+* A` and any `R`-module `M`, the
augmented unit-insertion cochain complex formed from iterated scalar extension and restriction is
exact in every degree, while the unaugmented Amitsur cochain complex starting at `A ⊗[R] M` in
degree zero is exact in every positive degree, has vanishing cohomology in all positive degrees, and
has degree-zero cohomology canonically isomorphic to `M` via the augmentation `M ⟶ A ⊗[R] M`.

All constructions use Mathlib's native scalar extension/restriction adjunction
(`ModuleCat.extendRestrictScalarsAdj`), native `CochainComplex` and `ShortComplex` homology, and
`Module.FaithfullyFlat.lTensor_exact_iff_exact` / `lTensor_injective_iff_injective`, with no
finiteness assumptions.

## Claims (`Statement.lean` / `Theorem.lean`)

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

- `Statement.lean`: transparent coface, differential, and cochain-complex definitions together with
  the three universe-polymorphic propositions under `Claim.*`.
- `Proof/CounitContraction.lean`: counit contracting homotopy after scalar extension and faithfully
  flat reflection of exactness and cohomology.
- `Theorem.lean`: public theorem gateway exporting `moduleDifferential_coface_structure`,
  `faithfullyFlat_augmented_exact`, and `faithfullyFlat_cohomology`.
