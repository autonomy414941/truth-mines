# Omitting Types, Countable Atomic & Prime Models, and the Ryll-Nardzewski Theorem

A pure-MIT Lean 4 formalization of three central theorems of countable first-order model theory—the **Extended (Countable) Omitting Types Theorem** (Henkin 1954; Orey 1956), **Vaught's Characterization, Uniqueness, and Existence Theorems for Countable Atomic and Prime Models** (Vaught 1961), and the **Ryll-Nardzewski–Engeler–Svenonius Theorem** (1959)—built directly on Mathlib's `FirstOrder.Language` and `Mathlib.ModelTheory.Topology.Types`.

## Main Theorems

- **Algebraic vs. topological isolation of complete types** (`OmittingTypes.lean`): for any theory `T` in a first-order language `L` and arbitrary variable type `α`, a complete type `p : T.CompleteType α` is isolated by a consistent formula (`IsIsolatedCompleteType T p`) if and only if `{p} = T.typesWith φ` for some `φ : L[[α]].Sentence`, if and only if `{p}` is open in Mathlib's Stone topology on `CompleteType T α`, if and only if `nhds p = pure p`.
- **Extended (Countable) Omitting Types Theorem** (`exists_countable_model_omitting_family`, `exists_countable_model_omitting_types`, `exists_countable_model_omitting_type`, `exists_countable_model_omitting_completeType` in `OmittingTypes.lean`): given a satisfiable theory `T` in a countable language `L` (`[Countable L.Symbols]`) and any countable family of non-isolated partial `n`-types over `T`, there exists a countable model of `T` (in any target universe `w`) omitting every type in the family simultaneously. Proved via an explicit countable stagewise Henkin witnessing + diagonal-omission construction in `L[[ℕ]]` instantiating the shared Henkin quotient model infrastructure (`henkinPrestructure`, `henkin_con_eq_mk`, `henkin_model`) from `TruthMines/Core/ModelTheory/CraigInterpolation/`.
- **Forth, Back-and-Forth, Characterization, Uniqueness, and Existence of Countable Atomic & Prime Models** (`AtomicAndPrime.lean`):
  - *Forth*: every countable atomic model of a complete theory `T` elementarily embeds into every nonempty model of `T` in any universe (`nonempty_elementaryEmbedding_of_isAtomicModel`, `isPrimeModel_of_isAtomicModel`).
  - *Back-and-Forth*: any two countable atomic models of a complete theory `T` are `L`-isomorphic (`nonempty_equiv_of_isAtomicModel`).
  - *Vaught's Characterization & Uniqueness*: in a countable language `L`, a model of a complete theory `T` is prime if and only if it is countable and atomic (`countable_of_isPrimeModel`, `isAtomicModel_of_isPrimeModel`, `isPrimeModel_iff_countable_and_isAtomicModel`), and any two prime models are `L`-isomorphic (`nonempty_equiv_of_isPrimeModel`).
  - *Vaught's Prime Model Existence Theorem*: a complete theory `T` in a countable language `L` admits a prime (equivalently countable atomic) model if and only if isolated types are dense in `CompleteType T (Fin n)` for every `n : ℕ` (`exists_primeModel_iff_dense_isolated`, `exists_countable_atomicModel_iff_dense_isolated`).
- **Ryll-Nardzewski–Engeler–Svenonius Theorem** (`ryll_nardzewski_tfae`, `ryll_nardzewski_tfae_of_exists_infinite`, `countablyCategorical_tfae` in `RyllNardzewski.lean`): for any complete theory `T` in a countable language `L` having no finite models (equivalently having an infinite model, `forall_infinite_iff_exists_infinite`), the following five conditions are equivalent (for any cardinal universe `w`):
  1. `T` is $\aleph_0$-categorical (`(Cardinal.aleph0 : Cardinal.{w}).Categorical T`),
  2. `CompleteType T (Fin n)` is `Finite` for every `n : ℕ`,
  3. every complete `n`-type over `T` is isolated for every `n : ℕ` (equivalently `DiscreteTopology (T.CompleteType (Fin n))`),
  4. every countable model of `T` is atomic (`IsAtomicModel T M`),
  5. the Lindenbaum–Tarski quotient `LindenbaumTarski T n` of `L.Formula (Fin n)` modulo `⇔[T]` (`Theory.iffSetoid`) is `Finite` for every `n : ℕ`.

## Mathlib v4.35.0 Reuse and Gap Notes

This package builds directly on Mathlib v4.35.0 without duplicating syntax, semantics, compactness, elementary maps, type spaces, or quotient structures:

- `Mathlib.ModelTheory.Syntax` & `Mathlib.ModelTheory.Semantics` (`FirstOrder.Language`, `L.Formula`, `L.BoundedFormula`, `L.Sentence`, `L.Theory`, `Formula.equivSentence`, `Formula.exClosure`, `BoundedFormula.restrictFreeVar`, `BoundedFormula.constantsVarsEquiv`, `Formula.iExs`, `Formula.iInf`, `L.infiniteTheory`, `model_infiniteTheory_iff`).
- `Mathlib.ModelTheory.Satisfiability` (`Theory.IsSatisfiable`, `Theory.isSatisfiable_iff_isFinitelySatisfiable`, `Theory.IsComplete`, `Theory.IsMaximal`, `Theory.ModelsBoundedFormula`, `Theory.ModelType`, `Cardinal.Categorical`).
- `Mathlib.ModelTheory.ElementaryMaps` & `Mathlib.ModelTheory.Skolem` (`ElementaryEmbedding`, `Equiv.toElementaryEmbedding`, `exists_small_elementarySubstructure`, `ElementarySubstructure.toModel`, `ModelType.shrink`).
- `Mathlib.ModelTheory.Encoding` (`Countable L.Symbols`, `Countable L[[α]].Symbols`, `Countable (Σ n, L.BoundedFormula α n)`, `Countable (L.Formula α)`).
- `Mathlib.ModelTheory.Quotients` (`L.Prestructure`, `L.quotientStructure`, `funMap_quotient_mk'`, `relMap_quotient_mk'`, `Term.realize_quotient_mk'`).
- `Mathlib.ModelTheory.Equivalence` (`Theory.Imp`, `Theory.Iff`, `Theory.iffSetoid`).
- `Mathlib.ModelTheory.Types` & `Mathlib.ModelTheory.Topology.Types` (`Theory.CompleteType`, `Theory.typeOf`, `Theory.realizedTypes`, `Theory.typesWith`, `isTopologicalBasis_range_typesWith`, `isOpen_typesWith`, `isClopen_typesWith`, `TotallySeparatedSpace (CompleteType T α)`; Mathlib also proves `CompactSpace` and `BaireSpace` on `CompleteType T α`, though those instances are non-`public` in Lean 4.35's `module` mode, so `RyllNardzewski.lean` proves `isCompact_univ_completeType` directly as a theorem from first-order compactness without introducing an orphan instance).

Mathlib v4.35.0 does not formalize partial types, omission, algebraic isolation of types, the Omitting Types Theorem, atomic or prime models, Vaught's characterization/uniqueness/existence theorems, or the Ryll-Nardzewski–Engeler–Svenonius Theorem. This package directly reuses the shared pure-MIT Henkin quotient model and constant-instantiation/existential-closure infrastructure from `TruthMines/Core/ModelTheory/CraigInterpolation/` (`RobinsonCraig.lean`: `henkin_witness_func`, `henkinPrestructure`, `henkin_con_eq_mk`, `henkin_model`; `LanguageSum.lean`: `instConstants`, `realize_instConstants`, `realize_exClosure_iff`), avoiding any duplication of Henkin quotient structures or truth lemmas.

## Modules

| Module | Contents |
|---|---|
| `OmittingTypes.lean` | Partial types (`RealizesType`, `OmitsType`), formula consistency (`IsConsistentFormula`), isolation (`IsolatesType`, `IsIsolatedType`, `IsIsolatedCompleteType`), equivalence with topological isolation in `CompleteType T α`, the Extended Omitting Types Theorem (`exists_countable_model_omitting_family`, `exists_countable_model_omitting_types`, `exists_countable_model_omitting_type`, `exists_countable_model_omitting_completeType`, `exists_countable_model_of_isSatisfiable`). |
| `AtomicAndPrime.lean` | `IsAtomicModel`, `IsPrimeModel`, cross-universe embedding `IsPrimeModel.nonempty_elementaryEmbedding`, one-step extension (`exists_snoc_typeOf_eq_of_isAtomic`), Forth (`nonempty_elementaryEmbedding_of_isAtomicModel`, `isPrimeModel_of_isAtomicModel`), Back-and-Forth (`nonempty_equiv_of_isAtomicModel`), prime ⇒ countable & atomic (`countable_of_isPrimeModel`, `isAtomicModel_of_isPrimeModel`, `isPrimeModel_iff_countable_and_isAtomicModel`, `nonempty_equiv_of_isPrimeModel`), and Vaught's Prime Model Existence Theorem (`dense_isolated_iff_forall_consistent_formula`, `exists_countable_atomicModel_iff_dense_isolated`, `exists_primeModel_iff_dense_isolated`). |
| `RyllNardzewski.lean` | `LindenbaumTarski`, `CountablyCategorical`, `exists_countable_model_realizing_completeType`, `forall_infinite_iff_exists_infinite`, `aleph0_categorical_iff_countablyCategorical`, `isCompact_univ_completeType`, `discreteTopology_completeType_iff_forall_isolated`, `finite_completeType_iff_forall_isolated`, `finite_completeType_iff_finite_lindenbaumTarski`, and the 5-way Ryll-Nardzewski–Engeler–Svenonius Theorem (`countablyCategorical_tfae`, `ryll_nardzewski_tfae`, `ryll_nardzewski_tfae_of_exists_infinite`, and direct pairwise equivalences). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `RealizesType`, `OmitsType`, `IsConsistentFormula`, `IsolatesType`, `IsIsolatedType`, `IsIsolatedCompleteType` | `OmittingTypes` | Chang & Keisler §2.2; Marker §4.2; Hodges §7.2 | Realization, omission, consistency, and algebraic isolation of partial and complete types. |
| `isIsolatedCompleteType_iff_exists_typesWith_eq_singleton`, `isIsolatedCompleteType_iff_isOpen_singleton`, `isIsolatedCompleteType_iff_nhds_eq_pure` | `OmittingTypes` | Marker §4.2; Hodges §7.2 | Exact equivalence between algebraic isolation and topological isolation in `CompleteType T α`. |
| `exists_countable_model_omitting_family`, `exists_countable_model_omitting_types`, `exists_countable_model_omitting_type` | `OmittingTypes` | Henkin 1954; Orey 1956; Chang & Keisler §2.2; Marker §4.2; Hodges §7.2 | Extended (Countable) Omitting Types Theorem and single-type corollary. |
| `IsAtomicModel`, `IsPrimeModel`, `IsPrimeModel.nonempty_elementaryEmbedding` | `AtomicAndPrime` | Vaught 1961; Marker §4.2; Hodges §7.2 | Atomic models and prime models (with cross-universe elementary embedding property). |
| `nonempty_elementaryEmbedding_of_isAtomicModel`, `isPrimeModel_of_isAtomicModel`, `nonempty_equiv_of_isAtomicModel` | `AtomicAndPrime` | Vaught 1961; Marker §4.2; Hodges §7.2 | Forth and Back-and-Forth theorems for countable atomic models. |
| `isPrimeModel_iff_countable_and_isAtomicModel`, `nonempty_equiv_of_isPrimeModel` | `AtomicAndPrime` | Vaught 1961; Marker §4.2; Hodges §7.2 | Characterization and uniqueness of prime models in countable languages. |
| `exists_primeModel_iff_dense_isolated`, `exists_countable_atomicModel_iff_dense_isolated` | `AtomicAndPrime` | Vaught 1961; Marker §4.2; Hodges §7.2 | Vaught's Prime Model Existence Theorem via density of isolated types. |
| `LindenbaumTarski`, `finite_completeType_iff_forall_isolated`, `finite_completeType_iff_finite_lindenbaumTarski` | `RyllNardzewski` | Chang & Keisler §2.3; Marker §4.4; Hodges §7.3 | Finiteness of Stone type spaces, isolation/discreteness, and Lindenbaum–Tarski quotients. |
| `ryll_nardzewski_tfae`, `ryll_nardzewski_tfae_of_exists_infinite`, `aleph0_categorical_iff_finite_completeType`, `aleph0_categorical_iff_forall_isolated`, `aleph0_categorical_iff_forall_countable_atomic`, `aleph0_categorical_iff_finite_lindenbaumTarski` | `RyllNardzewski` | Ryll-Nardzewski 1959; Engeler 1959; Svenonius 1959; Chang & Keisler §2.3; Marker §4.4; Hodges §7.3 | Full 5-way Ryll-Nardzewski–Engeler–Svenonius characterization of $\aleph_0$-categoricity. |

## References

- L. Henkin, "A generalization of the concept of $\omega$-consistency," *Journal of Symbolic Logic* 19 (1954), 183–196.
- S. Orey, "On $\omega$-consistency and related properties," *Journal of Symbolic Logic* 21 (1956), 246–252.
- C. Ryll-Nardzewski, "On the categoricity in power $\le \aleph_0$," *Bulletin de l'Académie Polonaise des Sciences, Série des Sciences Mathématiques, Astronomiques et Physiques* 7 (1959), 545–548.
- E. Engeler, "Äquivalenzklassen von $n$-Tupeln," *Zeitschrift für Mathematische Logik und Grundlagen der Mathematik* 5 (1959), 340–345.
- L. Svenonius, "$\aleph_0$-categoricity in first-order predicate calculus," *Theoria* 25 (1959), 82–94.
- R. L. Vaught, "Denumerable models of complete theories," in *Infinitistic Methods* (Pergamon Press / Państwowe Wydawnictwo Naukowe, 1961), 303–321.
- C. C. Chang & H. J. Keisler, *Model Theory* (3rd ed., North-Holland, 1990), §§2.2–2.3.
- W. Hodges, *Model Theory* (Cambridge University Press, 1993), §§7.2–7.3.
- D. Marker, *Model Theory: An Introduction* (Graduate Texts in Mathematics 217, Springer, 2002), §§4.2, 4.4.

## License

MIT License (see file headers `SPDX-License-Identifier: MIT`).
