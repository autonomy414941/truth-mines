# Boolean Completeness, Sikorski's Extension Theorem, and the Loomis–Sikorski Theorem

A reusable, universe-polymorphic Lean 4 formalization of the completeness, injectivity, and countable representation theory of Boolean algebras:

1. **Regular Open Complete Boolean Algebras and the Completion of a Boolean Algebra** (`RegularOpenCompletion.lean`), constructing `RegularOpen X` for any topological space `X` and proving the existence, Stone-space realization, universal property, and uniqueness of the completion of any Boolean algebra,
2. **Sikorski's Extension Theorem and Injectivity of Complete Boolean Algebras** (`SikorskiExtension.lean`), proving that complete Boolean algebras are precisely the injective Boolean algebras,
3. **σ-Complete Boolean Algebras and the Loomis–Sikorski Representation Theorem** (`LoomisSikorski.lean`), proving that every σ-complete Boolean algebra is σ-isomorphic to the quotient of a σ-algebra of sets modulo a σ-ideal.

## Main Theorems

- **Regular Open Complete Boolean Algebra** (`instCompleteBooleanAlgebra`, `IsRegularOpen`, `RegularOpen X := Heyting.Regular (TopologicalSpace.Opens X)` in `RegularOpenCompletion.lean`): equips Mathlib's `Heyting.Regular α` for any frame (`Order.Frame α`) with a scoped `CompleteBooleanAlgebra` via `Heyting.Regular.gi.liftCompleteLattice`, and proves the set-level formulas on `RegularOpen X` (`⊥ = ∅`, `⊤ = univ`, `U ⊓ V = U ∩ V`, `Uᶜ = interior Uᶜ`, `U ⊔ V = interior (closure (U ∪ V))`, `sSup S = interior (closure (⋃ U ∈ S, U))`, and `sInf S = interior (⋂ U ∈ S, U)`).
- **Regular-Open / Dedekind–MacNeille Completion & Uniqueness** (`BooleanCompletion`, `toCompletion`, `toCompletion_isDenseMap`, `toCompletion_isLUB`, `toCompletion_isGLB`, `completionExtend`, `completionExtend_unique`, `completionIso`, `completionIso_unique`, `completionEquivDedekindCut` in `RegularOpenCompletion.lean`): every Boolean algebra `B` embeds densely and regularly into `BooleanCompletion B := RegularOpen (StoneSpec B)`, preserving all existing suprema and infima; every complete Boolean homomorphism `B → D` into a complete Boolean algebra `D` extends uniquely to a complete homomorphism `BooleanCompletion B → D`; any two completions of `B` are uniquely order-isomorphic over `B`; and `BooleanCompletion B ≃o DedekindCut B`.
- **Sikorski's Extension Theorem & Injectivity Characterization** (`adjoin`, `extendSingle`, `exists_extendSingle`, `sikorski_extension_subalgebra`, `sikorski_extension`, `IsInjectiveBooleanAlgebra`, `completeBooleanAlgebraOfRetract`, `isInjectiveBooleanAlgebra_iff_forall_exists_isLUB` in `SikorskiExtension.lean`): every Boolean homomorphism `f : A → C` into a complete Boolean algebra `C` extends along every injective Boolean homomorphism `i : A → B` to a Boolean homomorphism `F : B → C` with `F.comp i = f`; conversely, every injective Boolean algebra is a retract of `BooleanCompletion C` and therefore complete.
- **Loomis–Sikorski Representation Theorem** (`IsSigmaComplete`, `SigmaBooleanHom`, `MeasurableSubsets`, `SigmaIdeal`, `SigmaQuotient`, `sdiff_iUnion_isNowhereDense_of_isLUB`, `exists_clopen_symmDiff_isMeagre`, `loomisSikorskiIso`, `loomisSikorskiSigmaHom`, `loomisSikorskiSigmaInv`, `loomis_sikorski_representation` in `LoomisSikorski.lean`): every σ-complete Boolean algebra `B` is isomorphic (as a σ-complete Boolean algebra, preserving all finite and countable suprema, infima, and complements) to the quotient of the clopen-generated σ-algebra on `StoneSpec B` modulo its σ-ideal of meagre sets.

## Reuse of `TruthMines/Core` and Mathlib

This package builds directly on Mathlib and `TruthMines.Core.Order.PriestleyStoneDuality.StoneDuality` with no global orphan instances:

- `TruthMines.Core.Order.PriestleyStoneDuality.StoneDuality` (`StoneSpec`, `stoneRepIso`, `PriestleySpec.isInducing_toFun`, and the compact Hausdorff structure on `StoneSpec B`).
- `Mathlib.Order.CompleteBooleanAlgebra` (`CompleteBooleanAlgebra`, `inf_sSup_eq`, `sSup_inf_sSup`), `Mathlib.Order.Completion` (`DedekindCut`, `DedekindCut.factorEmbedding`), `Mathlib.Order.BooleanSubalgebra` (`BooleanSubalgebra`), `Mathlib.Order.Hom.BoundedLattice` (`BoundedLatticeHom`, `OrderIsoClass.toBoundedLatticeHomClass`, `map_compl'`, `map_sdiff'`), `Mathlib.Order.SymmDiff` (`compl_symmDiff_compl`), and `Mathlib.Order.Zorn` (`zorn_le`).
- `Mathlib.Topology.Baire.Lemmas` (`not_isMeagre_of_isOpen`, `IsMeagre`, `IsNowhereDense`), `Mathlib.Topology.Baire.LocallyCompactRegular` (`BaireSpace.of_t2Space_locallyCompactSpace`), `Mathlib.Topology.Sets.Closeds` (`TopologicalSpace.Clopens`), and `Mathlib.MeasureTheory.MeasurableSpace.{Defs,MeasurablyGenerated}` (`MeasurableSpace`, `MeasurableSpace.generateFrom`, `MeasurableSpace.generateFrom_induction`, `Subtype (MeasurableSet : Set X → Prop)` and its `MeasurableSet.Subtype.instBooleanAlgebra`).
- **Mathlib `Heyting.Regular` integration**: `RegularOpen X` is defined directly as `abbrev RegularOpen X := Heyting.Regular (TopologicalSpace.Opens X)`, reusing `Heyting.Regular.instBooleanAlgebra` and lifting `sSup`/`sInf` via `Heyting.Regular.gi.liftCompleteLattice` as a `scoped instance` (zero duplicated `BooleanAlgebra`, zero global orphan instances). Mathlib does not provide `CompleteBooleanAlgebra (Heyting.Regular α)`, the Stone-space Boolean completion, Sikorski's Extension Theorem, or the Loomis–Sikorski Representation Theorem.

## Modules

| Module | Contents |
|---|---|
| `RegularOpenCompletion.lean` | `instCompleteBooleanAlgebra` (scoped on `Heyting.Regular α`), `IsRegularOpen`, `opens_coe_compl_compl`, `isRegular_opens_iff`, `RegularOpen X := Heyting.Regular (Opens X)`, `clopensToRegularOpen`, `IsDenseMap` and preservation of `IsLUB`/`IsGLB`, `exists_mem_stoneRepIso_subset_of_isOpen`, `BooleanCompletion`, `toCompletion`, universal property (`completionExtend`, `completionExtend_unique`), uniqueness (`completionIso`, `completionIso_unique`), and `completionEquivDedekindCut`. |
| `SikorskiExtension.lean` | Single-element adjunction `adjoin A x` (`adjoin_eq_closure`), one-step extension `extendSingle` / `exists_extendSingle`, Zorn proof of Sikorski's Extension Theorem (`sikorski_extension_subalgebra`, `sikorski_extension`), retract completeness (`completeBooleanAlgebraOfRetract`), and injectivity characterization (`IsInjectiveBooleanAlgebra`, `isInjectiveBooleanAlgebra_iff_forall_exists_isLUB`). |
| `LoomisSikorski.lean` | `IsSigmaComplete`, `cSupNat`, `cInfNat`, `SigmaBooleanHom`, `MeasurableSubsets X`, `SigmaIdeal B`, `SigmaQuotient I` (`BooleanAlgebra`, `IsSigmaComplete`, `mkSigmaHom`), Baire category on `StoneSpec B` (`stoneSpec_baireSpace`, `isMeagre_clopen_iff`, `sdiff_iUnion_isNowhereDense_of_isLUB`), meagre approximation (`exists_clopen_symmDiff_isMeagre`), and the Loomis–Sikorski Representation Theorem (`loomisSikorskiIso`, `loomisSikorskiSigmaHom`, `loomisSikorskiSigmaInv`, `loomis_sikorski_representation`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `instCompleteBooleanAlgebra`, `RegularOpen` | `RegularOpenCompletion` | Koppelberg Vol. 1, Thm. 1.37 | Scoped `CompleteBooleanAlgebra` on `Heyting.Regular α` (`Order.Frame α`) and regular open sets `RegularOpen X := Heyting.Regular (Opens X)`. |
| `BooleanCompletion`, `toCompletion`, `toCompletion_isDenseMap` | `RegularOpenCompletion` | Koppelberg Vol. 1, Thm. 4.19 & Prop. 7.17; Sikorski §35 | Regular-open completion `RegularOpen (StoneSpec B)` and dense regular embedding `B → BooleanCompletion B`. |
| `completionExtend`, `completionExtend_unique`, `completionIso`, `completionIso_unique` | `RegularOpenCompletion` | Koppelberg Vol. 1, Thm. 4.19; Sikorski §35 | Universal property for complete homomorphisms and uniqueness of the completion up to unique isomorphism. |
| `completionEquivDedekindCut` | `RegularOpenCompletion` | Koppelberg Vol. 1, Thm. 4.19 | Canonical order isomorphism `BooleanCompletion B ≃o DedekindCut B`. |
| `sikorski_extension_subalgebra`, `sikorski_extension` | `SikorskiExtension` | Sikorski (1948); Koppelberg Vol. 1, Thm. 5.9; Halmos §33 | Sikorski's Extension Theorem for homomorphisms into complete Boolean algebras. |
| `completeBooleanAlgebraOfRetract`, `isInjectiveBooleanAlgebra_iff_forall_exists_isLUB` | `SikorskiExtension` | Halmos §33; Koppelberg Vol. 1, Thm. 5.13 | Complete Boolean algebras are precisely the injective Boolean algebras. |
| `SigmaIdeal`, `SigmaQuotient`, `SigmaQuotient.instIsSigmaComplete` | `LoomisSikorski` | Sikorski §21–22 | σ-ideals, Boolean quotients modulo σ-ideals, and inheritance of σ-completeness. |
| `loomisSikorskiIso`, `loomisSikorskiSigmaHom`, `loomis_sikorski_representation` | `LoomisSikorski` | Loomis (1947); Sikorski (1948); Sikorski §29 Thm. 29.1 | Loomis–Sikorski Representation Theorem: every σ-complete Boolean algebra is σ-isomorphic to a σ-algebra of sets modulo a σ-ideal. |

## References

- L. H. Loomis, *On the representation of σ-complete Boolean algebras*, Bulletin of the American Mathematical Society 53 (1947), 757–760.
- R. Sikorski, *On the representation of Boolean algebras as fields of sets*, Fundamenta Mathematicae 35 (1948), 247–258.
- R. Sikorski, *A theorem on extension of homomorphisms*, Annales de la Société Polonaise de Mathématique 21 (1948), 332–335.
- P. R. Halmos, *Lectures on Boolean Algebras* (Van Nostrand, 1963), §33.
- R. Sikorski, *Boolean Algebras* (2nd ed., Springer, 1964), §§20–22, §29 (Thm. 29.1), §35.
- S. Koppelberg, *Handbook of Boolean Algebras*, Vol. 1 (North-Holland, 1989), Thm. 1.37, Thm. 4.19, Thm. 5.9, Thm. 5.13, Prop. 7.17.

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`), and every imported `TruthMines.Core.*` module is MIT-licensed.
