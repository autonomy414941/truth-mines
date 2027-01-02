# Preservation Theorems, Model-Completeness, and Quantifier Elimination

## Overview

This concept package formalizes classical first-order preservation, model-completeness, and
quantifier-elimination theorems missing from Mathlib, together with their application to the
theory `Language.order.dlo` of dense linear orders without endpoints:

| Claim (`Statement.lean` / `Theorem.lean`) | Theorem | Primary Source Locator |
|---|---|---|
| `los_tarski_theory` | Łoś–Tarski Preservation Theorem (theories): preserved under substructures iff semantically equivalent to a universal theory | Hodges (1993), Theorem 6.5.4 |
| `los_tarski_sentence` | Łoś–Tarski Preservation Theorem (sentences): preserved under substructures iff equivalent to a universal sentence; preserved under extensions iff equivalent to an existential sentence | Hodges (1993), Theorem 6.5.4 |
| `chang_los_suszko` | Chang–Łoś–Suszko Preservation Theorem: preserved under unions of chains iff semantically equivalent to a `∀∃` (universal-existential) theory | Hodges (1993), Theorem 6.5.9 |
| `robinson_model_completeness_test` | Robinson's Model-Completeness Test: model-completeness iff every model is existentially closed iff every formula is `T`-equivalent to an existential formula iff every formula is `T`-equivalent to a universal formula | Hodges (1993), Theorem 8.3.1 |
| `lindstrom_model_completeness_test` | Lindström's Model-Completeness Test: a satisfiable, chain-closed theory with no finite models that is `κ`-categorical for some infinite `κ ≥ |L|` is model-complete and complete | Hodges (1993), Theorem 8.3.4 |
| `quantifier_elimination_iff_substructure_complete` | Substructure-Completeness Characterization of Quantifier Elimination: a theory has quantifier elimination iff it is substructure-complete | Hodges (1993), Theorem 8.4.1; Marker (2002), §3.1 (Theorem 3.1.4) |
| `dlo_quantifier_elimination_and_model_complete` | Quantifier Elimination and Model-Completeness for `DLO`: `Language.order.dlo` is model-complete and admits quantifier elimination | Langford (1926); Hodges (1993), Theorems 8.3.4 and 8.4.1 |

## Mathlib Comparison and Edge-Case Conventions

- **Mathlib reuse:** The specification directly reuses Mathlib's `FirstOrder.Language`,
  `BoundedFormula.IsQF`, `BoundedFormula.IsUniversal`, `BoundedFormula.IsExistential`,
  `Theory.IsUniversal`, `Language.DirectLimit`, `ElementaryEmbedding`, `Theory.IsSatisfiable`,
  `Theory.IsComplete`, `Cardinal.Categorical`, and `Language.order.dlo`.
- **Local definitions:** The predicates `IsUniversalExistential`, `TheoryIsUniversalExistential`,
  `TheoryEquivalent`, `PreservedUnderSubstructures`, `SentencePreservedUnderSubstructures`,
  `SentencePreservedUnderExtensions`, `PreservedUnderChains`, `IsModelComplete`,
  `IsExistentiallyClosedModels`, `HasQuantifierElimination`, `qfDiagram`, and
  `IsSubstructureComplete` are defined locally in `Statement.lean` because Mathlib does not define
  them.
- **Models and empty substructures:** Matching Mathlib's `Theory.ModelType` and
  `Theory.IsSatisfiable` conventions, models of theories are nonempty structures (`[Nonempty M]`).
  Substructures `A` of a model `M` in `IsSubstructureComplete` are allowed to be empty when `L`
  has no constant symbols; `L[[A]]` then adds no new constants and `qfDiagram L A` consists of the
  quantifier-free `L`-sentences satisfied by `A`.

## Proof Architecture

- `Statement.lean`: Pure specification (`module`) declaring the vocabulary and the seven `Claim.*`
  propositions.
- `Proof/FormulaComplexity.lean`: Shared infrastructure on formula complexity, finite conjunctions
  and disjunctions, constant-expansion diagrams (`qfDiagram`), direct limits, Tarski–Vaught
  elementary chains, and existential-embedding extensions.
- `Proof/LosTarski.lean`: Diagram-and-compactness proofs of `los_tarski_theory` and both halves of
  `los_tarski_sentence`.
- `Proof/ChangLosSuszko.lean`: Sandwich chain construction (`A₀ ≤ B₀ ≤ A₁ ≤ B₁ ≤ …`) proving
  `chang_los_suszko` and its arbitrary directed-system corollary.
- `Proof/ModelCompleteness.lean`: Proofs of `robinson_model_completeness_test` (using diagrams,
  compactness, and elementary chains) and `lindstrom_model_completeness_test` (constructing an
  existentially closed model of cardinality `κ` via transfinite recursion and closing via
  unary-predicate pair relativization and downward Löwenheim–Skolem).
- `Proof/QuantifierElimination.lean`: Compactness and diagram proof of
  `quantifier_elimination_iff_substructure_complete`.
- `Proof/DLO.lean`: Application of Lindström's test (`dlo_isModelComplete`) and Cantor
  back-and-forth (`equiv_between_cg`) with `quantifier_elimination_iff_substructure_complete`
  (`dlo_hasQuantifierElimination`) to `Language.order.dlo`.
- `Theorem.lean`: Public concept gateway exporting the seven verified theorems matching
  `Statement.lean`.

## Primary Sources

- Wilfrid Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications 42, Cambridge
  University Press, 1993. DOI: [10.1017/CBO9780511551574](https://doi.org/10.1017/CBO9780511551574)
- David Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer,
  2002. DOI: [10.1007/b98860](https://doi.org/10.1007/b98860)
- C. H. Langford, *Some Theorems on Deducibility*, Annals of Mathematics (2) 28(1/4), 1926,
  pp. 16–40. DOI: [10.2307/1968352](https://doi.org/10.2307/1968352)

## Verification

```bash
lake build TruthMines.ModelTheory.PreservationAndQuantifierElimination.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/ModelTheory/PreservationAndQuantifierElimination/Statement.lean \
  TruthMines/ModelTheory/PreservationAndQuantifierElimination/Theorem.lean \
  TruthMines/ModelTheory/PreservationAndQuantifierElimination/Proof/*.lean
python3 tools/check_concepts.py
```
