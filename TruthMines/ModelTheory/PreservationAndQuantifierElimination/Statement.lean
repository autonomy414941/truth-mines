module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Satisfiability

/-!
# Preservation Theorems, Model-Completeness, and Quantifier Elimination

Definitions and theorem statements for classical first-order preservation, model-completeness, and
quantifier-elimination theorems (Hodges 1993; Marker 2002; Langford 1926):

1. Łoś–Tarski Preservation Theorem for theories (Hodges 1993, Theorem 6.5.4).
2. Łoś–Tarski Preservation Theorem for universal and existential sentences (Hodges 1993, Theorem 6.5.4).
3. Chang–Łoś–Suszko Preservation Theorem for unions of chains (Hodges 1993, Theorem 6.5.9).
4. Robinson's Model-Completeness Test (Hodges 1993, Theorem 8.3.1).
5. Lindström's Model-Completeness Test (Hodges 1993, Theorem 8.3.4).
6. Substructure-Completeness Characterizes Quantifier Elimination (Hodges 1993, Theorem 8.4.1;
   Marker 2002, §3.1, Theorem 3.1.4).
7. Quantifier Elimination and Model-Completeness for Dense Linear Orders without Endpoints
   (Langford 1926; Hodges 1993, Theorems 8.3.4 and 8.4.1).

## Mathlib Comparison and Edge-Case Conventions

- Mathlib (`Mathlib.ModelTheory`) provides `IsQF`, `IsUniversal`, `IsExistential`,
  `Theory.IsUniversal`, `Language.DirectLimit`, `ElementaryEmbedding`, `Theory.IsSatisfiable`,
  `Theory.IsComplete`, `Cardinal.Categorical`, and `Language.order.dlo`, which are reused
  directly. The predicates defined locally here (`IsUniversalExistential`, `qfDiagram`,
  `PreservedUnderSubstructures`, `PreservedUnderChains`, `IsModelComplete`,
  `IsExistentiallyClosedModels`, `HasQuantifierElimination`, and `IsSubstructureComplete`) are not
  present in Mathlib.
- Following Mathlib's `FirstOrder.Language.Theory.ModelType` and `Theory.IsSatisfiable`
  conventions, models of theories are nonempty structures (`[Nonempty M]`). Substructures `A` of a
  model `M` in `IsSubstructureComplete` may be empty when `L` has no constant symbols; in that case
  `L[[A]]` adds no new constants and `qfDiagram L A` consists of the quantifier-free `L`-sentences
  true in `A` (which is handled uniformly without restricting to nonempty substructures).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ModelTheory.PreservationAndQuantifierElimination

open FirstOrder FirstOrder.Language Cardinal

universe u v w

/-! ## Core Vocabulary -/

/-- A bounded formula is universal-existential (`∀∃`, or `Π₂`) if it is obtained from an
existential formula by prefixing zero or more universal quantifiers. -/
def IsUniversalExistential {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | _, .all φ => IsUniversalExistential φ
  | _, φ => φ.IsExistential

/-- A theory is universal-existential (`∀∃`, or inductive) if every sentence in it is
universal-existential. -/
def TheoryIsUniversalExistential {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ ⦃φ : L.Sentence⦄, φ ∈ T → IsUniversalExistential φ

/-- Two theories are semantically equivalent if they have the same nonempty models. -/
def TheoryEquivalent {L : Language.{u, v}} (T₁ T₂ : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T₁ ↔ M ⊨ T₂

/-- A theory is preserved under substructures (equivalently, under embeddings of nonempty
structures) if every nonempty structure embedding into a model of `T` also models `T`. -/
def PreservedUnderSubstructures {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
    (M ↪[L] N) → N ⊨ T → M ⊨ T

/-- A sentence is preserved under substructures if `{φ}` is preserved under substructures. -/
def SentencePreservedUnderSubstructures {L : Language.{u, v}} (φ : L.Sentence) : Prop :=
  PreservedUnderSubstructures ({φ} : L.Theory)

/-- A sentence is preserved under extensions if whenever a nonempty structure modeling `φ` embeds
into another nonempty structure, the target also models `φ`. -/
def SentencePreservedUnderExtensions {L : Language.{u, v}} (φ : L.Sentence) : Prop :=
  ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
    (M ↪[L] N) → M ⊨ φ → N ⊨ φ

/-- A theory is preserved under unions of chains (`ω`-chains) if the direct limit of any countable
chain of nonempty models of `T` along `L`-embeddings is again a model of `T`. -/
def PreservedUnderChains {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (G : ℕ → Type (max u v)) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)] [∀ i, G i ⊨ T]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h],
    Language.DirectLimit G f ⊨ T

/-- A theory is model-complete if every `L`-embedding between models of `T` is elementary. -/
def IsModelComplete {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N) (n : ℕ) (φ : L.Formula (Fin n))
    (x : Fin n → M), φ.Realize (f ∘ x) ↔ φ.Realize x

/-- Every model of `T` is existentially closed in `T`: every embedding between models of `T`
reflects existential formulas. -/
def IsExistentiallyClosedModels {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N) (n : ℕ) (φ : L.Formula (Fin n)),
    φ.IsExistential → ∀ (x : Fin n → M), φ.Realize (f ∘ x) → φ.Realize x

/-- A theory admits quantifier elimination if every formula in finitely many free variables is
`T`-equivalent to a quantifier-free formula. -/
def HasQuantifierElimination {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)),
    ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ T ⊨ᵇ (φ ⇔ ψ)

/-- The quantifier-free (open) diagram of an `L`-structure `M`: the set of all quantifier-free
`L[[M]]`-sentences satisfied by `M`. -/
def qfDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] : L[[M]].Theory :=
  { φ : L[[M]].Sentence | φ.IsQF ∧ M ⊨ φ }

/-- A theory `T` is substructure-complete if for every model `M` of `T` and every substructure
`A` of `M`, the theory `T ∪ qfDiagram(A)` in `L[[A]]` is complete. -/
def IsSubstructureComplete {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (M : T.ModelType.{u, v, max u v}) (A : L.Substructure M),
    ((L.lhomWithConstants A).onTheory T ∪ qfDiagram L A).IsComplete

/-! ## Claims -/

/-- **Łoś–Tarski Preservation Theorem (Theories)** (Hodges 1993, Theorem 6.5.4):
a first-order theory is preserved under substructures if and only if it is semantically equivalent
to a universal theory. -/
def Claim.los_tarski_theory.{u₁, v₁} : Prop :=
  ∀ (L : Language.{u₁, v₁}) (T : L.Theory),
    PreservedUnderSubstructures T ↔
      ∃ T' : L.Theory, T'.IsUniversal ∧ TheoryEquivalent T T'

/-- **Łoś–Tarski Preservation Theorem (Universal and Existential Sentences)**
(Hodges 1993, Theorem 6.5.4):
a first-order sentence is preserved under substructures if and only if it is logically equivalent
to a universal sentence, and preserved under extensions if and only if it is logically equivalent
to an existential sentence. -/
def Claim.los_tarski_sentence.{u₁, v₁} : Prop :=
  ∀ (L : Language.{u₁, v₁}) (φ : L.Sentence),
    (SentencePreservedUnderSubstructures φ ↔
      ∃ ψ : L.Sentence, ψ.IsUniversal ∧
        ∀ (M : Type (max u₁ v₁)) [L.Structure M] [Nonempty M], M ⊨ φ ↔ M ⊨ ψ) ∧
    (SentencePreservedUnderExtensions φ ↔
      ∃ ψ : L.Sentence, ψ.IsExistential ∧
        ∀ (M : Type (max u₁ v₁)) [L.Structure M] [Nonempty M], M ⊨ φ ↔ M ⊨ ψ)

/-- **Chang–Łoś–Suszko Preservation Theorem** (Hodges 1993, Theorem 6.5.9):
a first-order theory is preserved under unions of chains if and only if it is semantically
equivalent to a universal-existential (`∀∃`) theory. -/
def Claim.chang_los_suszko.{u₁, v₁} : Prop :=
  ∀ (L : Language.{u₁, v₁}) (T : L.Theory),
    PreservedUnderChains T ↔
      ∃ T' : L.Theory, TheoryIsUniversalExistential T' ∧ TheoryEquivalent T T'

/-- **Robinson's Model-Completeness Test** (Hodges 1993, Theorem 8.3.1):
a theory `T` is model-complete iff every model of `T` is existentially closed in `T`, iff every
formula is `T`-equivalent to an existential formula, iff every formula is `T`-equivalent to a
universal formula. -/
def Claim.robinson_model_completeness_test.{u₁, v₁} : Prop :=
  ∀ (L : Language.{u₁, v₁}) (T : L.Theory),
    (IsModelComplete T ↔ IsExistentiallyClosedModels T) ∧
    (IsModelComplete T ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin n)),
        ∃ ψ : L.Formula (Fin n), ψ.IsExistential ∧ T ⊨ᵇ (φ ⇔ ψ)) ∧
    (IsModelComplete T ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin n)),
        ∃ ψ : L.Formula (Fin n), ψ.IsUniversal ∧ T ⊨ᵇ (φ ⇔ ψ))

/-- **Lindström's Model-Completeness Test** (Hodges 1993, Theorem 8.3.4):
a satisfiable, chain-closed (`∀∃`-axiomatizable) theory with no finite models that is
`κ`-categorical for some infinite cardinal `κ ≥ |L|` is both model-complete and complete. -/
def Claim.lindstrom_model_completeness_test.{u₁, v₁, w₁} : Prop :=
  ∀ (L : Language.{u₁, v₁}) (T : L.Theory) (κ : Cardinal.{w₁}),
    PreservedUnderChains T →
    T.IsSatisfiable →
    (∀ M : T.ModelType.{u₁, v₁, max u₁ v₁}, Infinite M) →
    ℵ₀ ≤ κ →
    Cardinal.lift.{w₁} L.card ≤ Cardinal.lift.{max u₁ v₁} κ →
    κ.Categorical T →
    IsModelComplete T ∧ T.IsComplete

/-- **Substructure-Completeness Characterizes Quantifier Elimination**
(Hodges 1993, Theorem 8.4.1; Marker 2002, §3.1, Theorem 3.1.4):
a first-order theory admits quantifier elimination if and only if it is substructure-complete. -/
def Claim.quantifier_elimination_iff_substructure_complete.{u₁, v₁} : Prop :=
  ∀ (L : Language.{u₁, v₁}) (T : L.Theory),
    HasQuantifierElimination T ↔ IsSubstructureComplete T

/-- **Quantifier Elimination and Model-Completeness for Dense Linear Orders without Endpoints**
(Langford 1926; Hodges 1993, Theorems 8.3.4 and 8.4.1):
the first-order theory `Language.order.dlo` of dense linear orders without endpoints is
model-complete and admits quantifier elimination. -/
def Claim.dlo_quantifier_elimination_and_model_complete : Prop :=
  IsModelComplete Language.order.dlo ∧
  HasQuantifierElimination Language.order.dlo

end TruthMines.ModelTheory.PreservationAndQuantifierElimination
