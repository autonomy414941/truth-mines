# Craig's Interpolation, Robinson's Joint Consistency, and Beth's Definability Theorems

A reusable Lean 4 formalization of the three foundational interpolation and definability theorems of first-order model theory—**Craig's Interpolation Theorem**, **Robinson's Joint Consistency Theorem**, and **Beth's Definability Theorem**—for first-order languages of arbitrary cardinality and universe level.

## Main Theorems

- **Pushout (amalgamated union) of first-order languages** (`PushoutLang ι₁ ι₂` in `LanguageSum.lean`): given `ι₁ : L₀ →ᴸ L₁` and `ι₂ : L₀ →ᴸ L₂`, constructs the amalgamated union language `L₁ ∪_{L₀} L₂` with canonical `LHom` inclusions `pushoutInl` and `pushoutInr`, universal property (`pushoutElim`, `pushoutElim_unique`), injectivity when `ι₁, ι₂` are injective (`pushoutInl_injective`, `pushoutInr_injective`), and exact structure amalgamation (`amalgamateStructure`) for any two structures whose `L₀`-reducts agree.
- **Joint satisfiability of inseparable theories** (`isSatisfiable_pushout_of_isInseparable`, `isSatisfiable_pushout_iff_isInseparable` in `RobinsonCraig.lean`): for arbitrary `L₀, L₁, L₂` and `ι₁ : L₀ →ᴸ L₁`, `ι₂ : L₀ →ᴸ L₂`, the pushout theory `(pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂` is satisfiable if and only if `(T₁, T₂)` is inseparable over `L₀` (no `L₀`-sentence `θ` satisfies both `T₁ ⊨ᵇ ι₁.onSentence θ` and `T₂ ⊨ᵇ (ι₂.onSentence θ).not`). Proved via an explicit symmetric ω-stage Henkin witness tower, Zorn's lemma maximalization, and amalgamation of the shared Henkin quotient model.
- **Craig's Interpolation Theorem** (`craig_interpolation_theory`, `craig_interpolation`, `craig_interpolation_formula` in `RobinsonCraig.lean`):
  - *Theory form*: if `(pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂` is unsatisfiable, then there exists `θ : L₀.Sentence` with `T₁ ⊨ᵇ ι₁.onSentence θ` and `T₂ ⊨ᵇ (ι₂.onSentence θ).not`.
  - *Sentence form*: if `{(pushoutInl ι₁ ι₂).onSentence φ} ⊨ᵇ (pushoutInr ι₁ ι₂).onSentence ψ`, then there exists `θ : L₀.Sentence` with `{φ} ⊨ᵇ ι₁.onSentence θ` and `{ι₂.onSentence θ} ⊨ᵇ ψ`.
  - *Formula form*: for arbitrary free variable type `α`, if `(pushoutInl ι₁ ι₂).onFormula φ` semantically entails `(pushoutInr ι₁ ι₂).onFormula ψ` in all `(PushoutLang ι₁ ι₂)`-structures, then there exists an `L₀`-formula `θ : L₀.Formula α` interpolating between `φ` and `ψ`.
- **Robinson's Joint Consistency Theorem** (`robinson_joint_consistency` in `RobinsonCraig.lean`): if `T₀ : L₀.Theory` is complete, `T₁ : L₁.Theory` and `T₂ : L₂.Theory` are satisfiable, `ι₁.onTheory T₀ ⊆ T₁`, and `ι₂.onTheory T₀ ⊆ T₂`, then `(pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂` is satisfiable.
- **Beth's Definability Theorem** (`beth_definability_formula`, `beth_definability_rel`, `beth_definability_func`, `beth_definability_addRelation`, `beth_definability_addFunction` in `BethDefinability.lean`):
  - *Projective formula form*: for any `ι : L →ᴸ L'`, `ψ : L'.Formula α`, and `T : L'.Theory`, `T` implicitly defines `ψ` over `L` if and only if `T` explicitly defines `ψ` by an `L`-formula `φ : L.Formula α`.
  - *Relation form*: `T` implicitly defines an `n`-ary relation symbol `R : L'.Relations n` over `ι` if and only if there exists `φ : L.Formula (Fin n)` with `T ⊨ᵇ (R.formula Term.var).iff (ι.onFormula φ)`.
  - *Function form*: `T` implicitly defines an `n`-ary function symbol `f : L'.Functions n` over `ι` if and only if there exists `φ : L.Formula (Fin (n + 1))` with `T ⊨ᵇ (Formula.graph f).iff (ι.onFormula φ)`.
  - *Single-symbol specializations*: `beth_definability_addRelation` and `beth_definability_addFunction` for the canonical single-symbol extensions `addRelation L n` and `addFunction L n`.

## Mathlib v4.35.0 Reuse and Gap Notes

This package builds directly on Mathlib v4.35.0's `Mathlib.ModelTheory` library without redefining first-order syntax, semantics, compactness, or quotient structures:

- `Mathlib.ModelTheory.Syntax` (`FirstOrder.Language`, `L.Term`, `L.BoundedFormula`, `L.Formula`, `L.Sentence`, `L.Theory`, `Formula.equivSentence`, `Formula.exClosure`, `Formula.graph`, `BoundedFormula.subst`, `BoundedFormula.relabel`).
- `Mathlib.ModelTheory.Semantics` (`L.Structure`, `Structure.funMap`, `Structure.RelMap`, `Term.realize`, `BoundedFormula.Realize`, `Formula.Realize`, `Sentence.Realize`, `Theory.Model`, `Formula.realize_equivSentence`, `Formula.realize_graph`).
- `Mathlib.ModelTheory.Satisfiability` (`Theory.IsSatisfiable`, `Theory.IsFinitelySatisfiable`, `Theory.isSatisfiable_iff_isFinitelySatisfiable`, `Theory.IsComplete`, `Theory.IsMaximal`, `Theory.ModelsBoundedFormula` (`⊨ᵇ`), `Theory.models_iff_not_satisfiable`, `Theory.ModelType`).
- `Mathlib.ModelTheory.LanguageMap` (`LHom`, `LEquiv`, `Language.withConstants` (`L[[α]]`), `lhomWithConstants`, `lhomWithConstantsMap`, `LHom.addConstants`, `LHom.reduct`, `LHom.IsExpansionOn`, `constantsOn.structure`).
- `Mathlib.ModelTheory.Quotients` (`Language.Prestructure`, `Language.quotientStructure`, `funMap_quotient_mk'`, `relMap_quotient_mk'`).
- `Mathlib.Order.Zorn` (`zorn_le_nonempty₀`).

Mathlib v4.35.0 does not contain pushouts/amalgamated unions of first-order languages, inseparable pairs of theories, symmetric Henkin witness towers, Craig's Interpolation Theorem, Robinson's Joint Consistency Theorem, or Beth's Definability Theorem, and `TruthMines/Core/ModelTheory/` previously contained no modules.

## Modules

| Module | Contents |
|---|---|
| `LanguageSum.lean` | Amalgamated pushout of types `PushoutType` and languages `PushoutLang`, canonical inclusions `pushoutInl`/`pushoutInr`, universal eliminator `pushoutElim`, injectivity lemmas, exact structure amalgamation `amalgamateStructure`, constant reassociation `withConstantsSumEquiv`, universal closure `allClosure`, and bounded-variable constant instantiation `instConstants`. |
| `RobinsonCraig.lean` | Separability/inseparability over a shared language (`IsSeparable`, `IsInseparable`), compactness and single-sentence extension lemmas, Henkin witness axioms (`henkinWitness`), symmetric ω-stage Henkin tower (`HenkinStage`, `HenkinLimit`, `henkinTower`), Zorn maximalization of inseparable pairs, shared Henkin quotient model and Truth Lemma (`henkin_truth`, `henkin_model`), `isSatisfiable_pushout_of_isInseparable`, `isSatisfiable_pushout_iff_isInseparable`, `craig_interpolation_theory`, `craig_interpolation`, `craig_interpolation_formula`, and `robinson_joint_consistency`. |
| `BethDefinability.lean` | Implicit and explicit definability predicates for formulas, relation symbols, and function symbols (`ImplicitlyDefinesFormula`/`ExplicitlyDefinesFormula`, `ImplicitlyDefinesRel`/`ExplicitlyDefinesRel`, `ImplicitlyDefinesFunc`/`ExplicitlyDefinesFunc`), `beth_definability_formula`, `beth_definability_rel`, `beth_definability_func`, their bidirectional equivalences, and single-symbol extension specializations (`addRelation`, `addFunction`, `beth_definability_addRelation`, `beth_definability_addFunction`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `PushoutLang`, `pushoutInl`, `pushoutInr`, `pushoutElim` | `LanguageSum` | Chang & Keisler §2.2; Hodges §6.6 | Amalgamated union $L_1 \cup_{L_0} L_2$ of first-order languages and its pushout universal property. |
| `amalgamateStructure` | `LanguageSum` | Chang & Keisler §2.2 | Unique `(PushoutLang ι₁ ι₂)`-structure on $M$ amalgamating compatible $L_1$- and $L_2$-structures. |
| `IsSeparable`, `IsInseparable` | `RobinsonCraig` | Chang & Keisler §2.2; Hodges §6.6 | Separability and inseparability of $(T_1, T_2)$ by an $L_0$-sentence. |
| `isSatisfiable_pushout_iff_isInseparable` | `RobinsonCraig` | Chang & Keisler §2.2; Hodges §6.6 | Pushout theory $T_1 \cup T_2$ is satisfiable iff $(T_1, T_2)$ is inseparable over $L_0$. |
| `craig_interpolation_theory`, `craig_interpolation`, `craig_interpolation_formula` | `RobinsonCraig` | Chang & Keisler Thm. 2.2.20; Hodges Thm. 6.6.3; Marker Thm. 4.2.4 | Craig's Interpolation Theorem in theory, sentence, and arbitrary-variable formula forms. |
| `robinson_joint_consistency` | `RobinsonCraig` | Chang & Keisler Thm. 2.2.23; Hodges Thm. 6.6.1; Marker Thm. 4.2.1 | Robinson's Joint Consistency Theorem for satisfiable extensions of a complete $L_0$-theory. |
| `beth_definability_formula`, `implicitlyDefinesFormula_iff_explicitlyDefinesFormula` | `BethDefinability` | Hodges Thm. 6.6.4 | Projective Beth Definability Theorem for arbitrary formulas over a sublanguage. |
| `beth_definability_rel`, `beth_definability_func` | `BethDefinability` | Chang & Keisler Thm. 2.2.22; Marker Thm. 4.2.3 | Beth's Definability Theorem for relation symbols and function symbols (via `Formula.graph`). |
| `beth_definability_addRelation`, `beth_definability_addFunction` | `BethDefinability` | Chang & Keisler Thm. 2.2.22 | Specializations to single-symbol language extensions `addRelation L n` and `addFunction L n`. |

## References

- C. C. Chang & H. J. Keisler, *Model Theory* (3rd ed., North-Holland, 1990), §2.2, Theorems 2.2.20 (Craig's Interpolation Theorem), 2.2.22 (Beth's Definability Theorem), and 2.2.23 (Robinson's Joint Consistency Theorem).
- W. Hodges, *Model Theory* (Cambridge University Press, 1993), §6.6, Theorems 6.6.1 (Robinson's Joint Consistency Theorem), 6.6.3 (Craig's Interpolation Theorem), and 6.6.4 (Projective Beth's Theorem).
- D. Marker, *Model Theory: An Introduction* (Graduate Texts in Mathematics 217, Springer, 2002), §4.2, Theorems 4.2.1, 4.2.3, and 4.2.4.

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports (all external imports are standard Mathlib modules).
