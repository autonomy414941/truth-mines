# Ehrenfeucht–Fraïssé Games, Countable Homogeneous & Saturated Models, and Vaught's Never-Two Theorem

A pure-MIT Lean 4 formalization of three foundational pillars of first-order model theory—the **Ehrenfeucht–Fraïssé Theorem** and **Back-and-Forth Isomorphism Theorem** (Fraïssé 1954; Ehrenfeucht 1961), the structure, uniqueness, and existence theory of **Countable Homogeneous and Countable Saturated Models** (Marker §4.2–4.3; Hodges Ch. 3 & §7.2; Chang & Keisler §2.3), and **Vaught's Never-Two Theorem** ($I(T, \aleph_0) \ne 2$, Vaught 1961)—built directly on Mathlib's `FirstOrder.Language` and `TruthMines/Core/ModelTheory/OmittingTypes/`.

## Module Overview

| Module | Main Contents |
| --- | --- |
| [`EhrenfeuchtFraisse.lean`](EhrenfeuchtFraisse.lean) | Quantifier rank `quantifierRank`, `k`-elementary equivalence `ElemEquivRank`, finite-round Ehrenfeucht–Fraïssé games (`HasDuplicatorStrategyAt`, `HasDuplicatorStrategy`), Hintikka/Scott rank-`k` characteristic formulas (`HintikkaCode`, `hintikkaFormula`), full Ehrenfeucht–Fraïssé biconditional for finite relational languages, and the countable Back-and-Forth Isomorphism Theorem (`BackAndForthSystem`, `nonempty_equiv_of_backAndForth`). |
| [`HomogeneousAndSaturated.lean`](HomogeneousAndSaturated.lean) | Parameter expansions `paramTheory` and `withConstantsAddLEquiv`, countable elementary homogeneity `IsCountablyHomogeneous` (distinct from Mathlib's quantifier-free `IsUltrahomogeneous`), countable saturation `IsCountablySaturated`, homogeneity & $\omega$-universality of countably saturated models, uniqueness of countable saturated models, Tarski–Vaught elementary chains (`elementaryChainOf`), and the existence criterion for countable saturated models. |
| [`VaughtNeverTwo.lean`](VaughtNeverTwo.lean) | Countable type-space density of isolated types (`dense_isolated_of_countable_completeType`), prime model existence from countably many types (`exists_primeModel_of_countable_types`), isolation descent from parameter expansions (`isIsolatedCompleteType_of_forall_isolated_paramTheory`), and Vaught's Never-Two Theorem in relational, 3-model, and cardinal forms (`not_two_countable_models`, `exists_third_countable_model_of_not_equiv`, `card_countableModelClass_ne_two`, `card_countablyInfiniteModelClass_ne_two`). |

## Main Theorems

| Theorem | Module | Textbook Reference |
| --- | --- | --- |
| `elemEquivRank_of_hasDuplicatorStrategy` | `EhrenfeuchtFraisse.lean` | Soundness of EF games in arbitrary first-order languages (Marker Thm 2.4.6(a); Hodges Thm 3.3.2(a)). |
| `hasDuplicatorStrategy_iff_elemEquivRank` | `EhrenfeuchtFraisse.lean` | Full Ehrenfeucht–Fraïssé Theorem for finite relational languages via Hintikka/Scott rank-`k` formulas (Fraïssé 1954; Ehrenfeucht 1961; Marker Thm 2.4.6; Hodges Thm 3.3.2). |
| `elementarilyEquivalent_of_backAndForth` | `EhrenfeuchtFraisse.lean` | Any two structures (of arbitrary cardinality) admitting a back-and-forth system are elementarily equivalent (Hodges Cor. 3.3.3). |
| `nonempty_equiv_of_backAndForth` | `EhrenfeuchtFraisse.lean` | Countable Back-and-Forth Isomorphism Theorem (Marker §2.4; Hodges Thm 3.2.5). |
| `isCountablyHomogeneous_iff_exists_equiv` | `HomogeneousAndSaturated.lean` | Back-and-forth characterization of countable elementary homogeneity via automorphisms (Marker Prop. 4.2.13; Chang & Keisler Prop. 2.3.14). |
| `isCountablyHomogeneous_of_isAtomicModel` | `HomogeneousAndSaturated.lean` | Every atomic model of a complete theory is countably homogeneous (Marker Prop. 4.2.14). |
| `isCountablySaturated_withConstants` | `HomogeneousAndSaturated.lean` | Countable saturation is preserved under expanding a model by finitely many constant parameters. |
| `isCountablyHomogeneous_of_isCountablySaturated` | `HomogeneousAndSaturated.lean` | Every countably saturated model is countably homogeneous (Marker Prop. 4.3.3; Chang & Keisler §2.3). |
| `nonempty_elementaryEmbedding_of_isCountablySaturated` | `HomogeneousAndSaturated.lean` | $\omega$-universality of countably saturated models: every countable elementarily equivalent model elementarily embeds into it (Marker Lemma 4.3.2). |
| `completeType_realized_of_isCountablySaturated` | `HomogeneousAndSaturated.lean` | Realization of every complete `n`-type over `T` in a countably saturated model of a complete theory `T`. |
| `nonempty_equiv_of_isCountablySaturated` | `HomogeneousAndSaturated.lean` | Uniqueness of countable saturated models (Marker Thm 4.3.7(a); Chang & Keisler Thm 2.3.13). |
| `elementaryChainOf` | `HomogeneousAndSaturated.lean` | Tarski–Vaught Elementary Chain Theorem for directed systems of elementary embeddings via `Language.DirectLimit` (Marker Thm 2.5.2; Chang & Keisler Thm 3.1.13). |
| `exists_countablySaturated_iff_countable_types` | `HomogeneousAndSaturated.lean` | Existence criterion for countable saturated models: a complete theory `T` in a countable language has a countable saturated model iff `CompleteType T (Fin n)` is countable for all `n : ℕ` (Marker Thm 4.3.7(b); Chang & Keisler Thm 2.3.13). |
| `dense_isolated_of_countable_completeType` | `VaughtNeverTwo.lean` | Countable type-space density lemma: if `CompleteType T (Fin n)` is countable, isolated types are dense in `CompleteType T (Fin n)` (Marker Lemma 4.2.15 / Cor. 4.3.9). |
| `exists_primeModel_of_countable_types` | `VaughtNeverTwo.lean` | Existence of prime (countable atomic) models for complete theories with countably many complete `n`-types for each `n` (Marker Thm 4.3.10; Chang & Keisler Thm 2.3.4). |
| `not_two_countable_models` / `exists_third_countable_model_of_not_equiv` | `VaughtNeverTwo.lean` | **Vaught's Never-Two Theorem (1961)**: given two non-isomorphic countable models of a complete theory in a countable language, there exists a third countable model non-isomorphic to both (Vaught 1961; Marker Thm 4.3.21; Hodges Thm 7.2.7; Chang & Keisler Thm 2.3.15). |
| `card_countableModelClass_ne_two` / `card_countablyInfiniteModelClass_ne_two` | `VaughtNeverTwo.lean` | Cardinal forms of Vaught's Never-Two Theorem: `#(CountableModelClass T) ≠ 2` and `#(CountablyInfiniteModelClass T) ≠ 2` ($I(T, \aleph_0) \ne 2$). |

## Reuse Notes

This package builds directly on Mathlib and existing pure-MIT `TruthMines/Core/ModelTheory/` libraries with no duplicated definitions or proofs:

- **Mathlib** (`Mathlib.ModelTheory.*`, `Mathlib.SetTheory.Cardinal.Basic`, `Mathlib.Basic.Finite.Sigma`): `FirstOrder.Language`, `BoundedFormula`, `Formula`, `Sentence`, `Theory`, `Theory.CompleteType`, `Theory.ModelType`, `Theory.isSatisfiable_iff_isFinitelySatisfiable`, `ElementaryEmbedding`, `ElementaryEmbedding.ofModelsElementaryDiagram`, `Language.elementaryDiagram`, `Language.Equiv`, `Language.DirectLimit`, `LHom`, `LEquiv`, `LHom.IsExpansionOn`, `Sentence.cardGe`.
- **`TruthMines/Core/ModelTheory/OmittingTypes/`**: `IsConsistentFormula`, `IsolatesType`, `IsIsolatedCompleteType`, `completeTypeFormulaSet`, `typeOf_comp_elementaryEmbedding`, `exists_countable_model_of_isSatisfiable`, `IsAtomicModel`, `IsPrimeModel`, `exists_snoc_typeOf_eq_of_isAtomic`, `isAtomicModel_iff_of_equiv`, `countable_of_isPrimeModel`, `isAtomicModel_of_isPrimeModel`, `nonempty_equiv_of_isAtomicModel`, `dense_isolated_iff_forall_consistent_formula`, `exists_primeModel_iff_dense_isolated`, `exists_countable_model_realizing_completeType`, `finite_completeType_iff_forall_isolated`.
- **`TruthMines/Core/ModelTheory/CraigInterpolation/LanguageSum.lean`**: `realize_exClosure_iff`.

## References

- R. Fraïssé, "Sur quelques classifications des systèmes de relations," *Publications Scientifiques de l'Université d'Alger, Série A* 1 (1954), 35–182.
- A. Ehrenfeucht, "An application of games to the completeness problem for formalized theories," *Fundamenta Mathematicae* 49 (1961), 129–141.
- R. L. Vaught, "Denumerable models of complete theories," in *Infinitistic Methods* (Pergamon Press / Państwowe Wydawnictwo Naukowe, 1961), 303–321.
- C. C. Chang & H. J. Keisler, *Model Theory* (3rd ed., North-Holland, 1990), §§2.3, 3.1.
- W. Hodges, *Model Theory* (Cambridge University Press, 1993), Ch. 3 & §7.2.
- D. Marker, *Model Theory: An Introduction* (Graduate Texts in Mathematics 217, Springer, 2002), §§2.4–2.5 & §§4.2–4.3.

## License

MIT License (see file headers `SPDX-License-Identifier: MIT`).
