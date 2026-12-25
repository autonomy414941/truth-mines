module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log

/-!
# Statements for Count-Free `L^k` Quantifier-Rank Upper Bounds (`k ≥ 4`)

Defines finite relational signatures and structures, the `SimpleGraph` embedding, the `k`-variable
fragment `LFormula σ k` of standard first-order logic with equality (without counting quantifiers),
quantifier rank, Tarski satisfaction, and the three headline quantifier-rank claims.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CountFreeWeisfeilerLeman

/-- A finite relational vocabulary (signature) assigning an arity to each relation symbol. -/
structure RelSignature where
  /-- Type of relation symbols. -/
  Rel : Type
  /-- Arity of each relation symbol. -/
  arity : Rel → ℕ
  [fintypeRel : Fintype Rel]
  [decEqRel : DecidableEq Rel]

attribute [instance] RelSignature.fintypeRel RelSignature.decEqRel

/-- A relational `σ`-structure over universe `V`. -/
structure RelStructure (σ : RelSignature) (V : Type) where
  /-- Truth value of each relation symbol on tuples of universe elements. -/
  relMap : (R : σ.Rel) → (Fin (σ.arity R) → V) → Bool

/-- Canonical binary signature with a single binary adjacency relation symbol. -/
def graphSignature : RelSignature where
  Rel := Unit
  arity _ := 2

/-- Canonical view of a `SimpleGraph V` as a binary `RelStructure`. -/
def RelStructure.ofSimpleGraph {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] :
    RelStructure graphSignature V where
  relMap _ args :=
    decide (G.Adj (args ⟨0, by simp [graphSignature]⟩) (args ⟨1, by simp [graphSignature]⟩))

/-- Formulas of the `k`-variable fragment `L^k(σ)` of first-order logic with equality and without
counting quantifiers. Variables are indexed by `Fin k`. -/
inductive LFormula (σ : RelSignature) (k : ℕ) : Type
  | eq : Fin k → Fin k → LFormula σ k
  | rel : (R : σ.Rel) → (Fin (σ.arity R) → Fin k) → LFormula σ k
  | not : LFormula σ k → LFormula σ k
  | and : LFormula σ k → LFormula σ k → LFormula σ k
  | or : LFormula σ k → LFormula σ k → LFormula σ k
  | ex : Fin k → LFormula σ k → LFormula σ k
  | all : Fin k → LFormula σ k → LFormula σ k

namespace LFormula

/-- Standard quantifier rank of a formula in `L^k(σ)`. -/
def qrank {σ : RelSignature} {k : ℕ} : LFormula σ k → ℕ
  | .eq _ _ => 0
  | .rel _ _ => 0
  | .not φ => φ.qrank
  | .and φ ψ => max φ.qrank ψ.qrank
  | .or φ ψ => max φ.qrank ψ.qrank
  | .ex _ φ => φ.qrank + 1
  | .all _ φ => φ.qrank + 1

/-- Set of free variables of a formula in `L^k(σ)`. -/
def freeVars {σ : RelSignature} {k : ℕ} : LFormula σ k → Finset (Fin k)
  | .eq i j => {i, j}
  | .rel _ args => Finset.univ.image args
  | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .ex i φ => φ.freeVars.erase i
  | .all i φ => φ.freeVars.erase i

/-- A formula is a sentence (closed formula) if it has no free variables. -/
def IsSentence {σ : RelSignature} {k : ℕ} (φ : LFormula σ k) : Prop :=
  φ.freeVars = ∅

/-- Standard Tarski satisfaction of an `L^k(σ)`-formula under variable assignment `α : Fin k → V`. -/
def Satisfies {σ : RelSignature} {k : ℕ} {V : Type} (A : RelStructure σ V) :
    LFormula σ k → (Fin k → V) → Prop
  | .eq i j, α => α i = α j
  | .rel R args, α => A.relMap R (fun m => α (args m)) = true
  | .not φ, α => ¬ Satisfies A φ α
  | .and φ ψ, α => Satisfies A φ α ∧ Satisfies A ψ α
  | .or φ ψ, α => Satisfies A φ α ∨ Satisfies A ψ α
  | .ex i φ, α => ∃ w : V, Satisfies A φ (Function.update α i w)
  | .all i φ, α => ∀ w : V, Satisfies A φ (Function.update α i w)

/-- A structure `A` models a formula `φ` universally across assignments (standard truth for closed
sentences on nonempty universes). -/
def Models {σ : RelSignature} {k : ℕ} {V : Type} (A : RelStructure σ V) (φ : LFormula σ k) : Prop :=
  ∀ α : Fin k → V, φ.Satisfies A α

end LFormula

/-- **Uniform Count-Free `L^k` Quantifier-Rank Upper Bound (`k ≥ 4`, `n ≥ 2`)**. -/
def Claim.exists_separating_Lk_sentence_uniform : Prop :=
  ∀ {σ : RelSignature} {k : ℕ}, 4 ≤ k →
    ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
      (A : RelStructure σ V) (B : RelStructure σ W),
      2 ≤ Fintype.card V →
      ∀ {φ₀ : LFormula σ k}, φ₀.IsSentence → ¬ (φ₀.Models A ↔ φ₀.Models B) →
      ∃ ψ : LFormula σ k,
        ψ.IsSentence ∧
        ψ.qrank ≤ 18 * (Fintype.card V) ^ (k - 1) / Nat.log 2 (Fintype.card V) + k ∧
        ψ.Models A ∧ ¬ ψ.Models B

/-- **Factorial-Divided Count-Free `L^k` Quantifier-Rank Upper Bound (`k ≥ 4`, `n ≥ max 2 (k - 3)`)**. -/
def Claim.exists_separating_Lk_sentence_factorial : Prop :=
  ∀ {σ : RelSignature} {k : ℕ}, 4 ≤ k →
    ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
      (A : RelStructure σ V) (B : RelStructure σ W),
      2 ≤ Fintype.card V → k - 3 ≤ Fintype.card V →
      ∀ {φ₀ : LFormula σ k}, φ₀.IsSentence → ¬ (φ₀.Models A ↔ φ₀.Models B) →
      ∃ ψ : LFormula σ k,
        ψ.IsSentence ∧
        ψ.qrank ≤ 3 * (Fintype.card V) ^ (k - 3) +
          30 * (Fintype.card V) ^ (k - 1) / ((k - 3).factorial * Nat.log 2 (Fintype.card V)) + k ∧
        ψ.Models A ∧ ¬ ψ.Models B

/-- **Specialization to Finite Simple Graphs (`k ≥ 4`)**. -/
def Claim.exists_separating_graph_Lk_sentence_factorial : Prop :=
  ∀ {k : ℕ}, 4 ≤ k →
    ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      2 ≤ Fintype.card V → k - 3 ≤ Fintype.card V →
      ∀ {φ₀ : LFormula graphSignature k}, φ₀.IsSentence →
        ¬ (φ₀.Models (RelStructure.ofSimpleGraph G) ↔
           φ₀.Models (RelStructure.ofSimpleGraph H)) →
      ∃ ψ : LFormula graphSignature k,
        ψ.IsSentence ∧
        ψ.qrank ≤ 3 * (Fintype.card V) ^ (k - 3) +
          30 * (Fintype.card V) ^ (k - 1) / ((k - 3).factorial * Nat.log 2 (Fintype.card V)) + k ∧
        ψ.Models (RelStructure.ofSimpleGraph G) ∧
        ¬ ψ.Models (RelStructure.ofSimpleGraph H)

end TruthMines.Results.CountFreeWeisfeilerLeman
