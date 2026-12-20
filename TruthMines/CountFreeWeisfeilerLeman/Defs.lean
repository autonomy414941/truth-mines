module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Count-Free Weisfeiler–Leman Refinement and Finite-Variable First-Order Logic `L^k`

Defines finite relational signatures and structures, the `SimpleGraph` embedding, the `k`-variable
fragment `LFormula σ k` of standard first-order logic with equality (`=`, `R`, `¬`, `∧`, `∨`, `∃`,
`∀`, without counting quantifiers), quantifier rank, Tarski satisfaction, and the `(d + 1)`-atomic-
augmented count-free `d`-dimensional Weisfeiler–Leman refinement `cfwlColor` capturing `L^{d+1}(σ)`
over finite relational signatures of arbitrary arity.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CountFreeWeisfeilerLeman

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

/-! ## `k`-variable first-order logic `L^k` without counting quantifiers -/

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

lemma satisfies_congr {σ : RelSignature} {k : ℕ} {V : Type} (A : RelStructure σ V)
    (φ : LFormula σ k) {α β : Fin k → V} (h : ∀ i ∈ φ.freeVars, α i = β i) :
    φ.Satisfies A α ↔ φ.Satisfies A β := by
  induction φ generalizing α β with
  | eq i j =>
    simp only [Satisfies, freeVars, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rw [h i (Or.inl rfl), h j (Or.inr rfl)]
  | rel R args =>
    simp only [Satisfies]
    have hfun : (fun m => α (args m)) = (fun m => β (args m)) := by
      funext m
      exact h (args m) (Finset.mem_image_of_mem args (Finset.mem_univ m))
    rw [hfun]
  | not φ ih =>
    simp only [Satisfies, freeVars] at h ⊢
    exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    simp only [Satisfies, freeVars, Finset.mem_union] at h ⊢
    exact and_congr (ihφ (fun i hi => h i (Or.inl hi))) (ihψ (fun i hi => h i (Or.inr hi)))
  | or φ ψ ihφ ihψ =>
    simp only [Satisfies, freeVars, Finset.mem_union] at h ⊢
    exact or_congr (ihφ (fun i hi => h i (Or.inl hi))) (ihψ (fun i hi => h i (Or.inr hi)))
  | ex i φ ih =>
    simp only [Satisfies, freeVars] at h ⊢
    refine exists_congr (fun w => ih (fun j hj => ?_))
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Function.update_of_ne hji, h j (Finset.mem_erase.mpr ⟨hji, hj⟩)]
  | all i φ ih =>
    simp only [Satisfies, freeVars] at h ⊢
    refine forall_congr' (fun w => ih (fun j hj => ?_))
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Function.update_of_ne hji, h j (Finset.mem_erase.mpr ⟨hji, hj⟩)]

lemma models_iff_satisfies_of_isSentence {σ : RelSignature} {k : ℕ} {V : Type}
    (A : RelStructure σ V) {φ : LFormula σ k} (hφ : φ.IsSentence) (α₀ : Fin k → V) :
    φ.Models A ↔ φ.Satisfies A α₀ := by
  constructor
  · intro h
    exact h α₀
  · intro h α
    refine (satisfies_congr A φ ?_).mp h
    intro i hi
    rw [hφ] at hi
    exact False.elim (Finset.notMem_empty i hi)

end LFormula

/-! ## Count-free `d`-dimensional Weisfeiler–Leman colorings -/

/-- Atomic isomorphism type of an `m`-tuple in a `σ`-structure: records all pairwise equalities
and all relation truth values on `m`-element indexings. -/
def AtomicType (σ : RelSignature) (m : ℕ) : Type :=
  (Fin m → Fin m → Bool) × ((R : σ.Rel) → (Fin (σ.arity R) → Fin m) → Bool)

instance (σ : RelSignature) (m : ℕ) : DecidableEq (AtomicType σ m) :=
  inferInstanceAs (DecidableEq ((Fin m → Fin m → Bool) × ((R : σ.Rel) → (Fin (σ.arity R) → Fin m) → Bool)))

/-- Atomic type of a tuple `u : Fin m → V` in `A : RelStructure σ V`. -/
def atomicTypeOf {σ : RelSignature} {V : Type} [DecidableEq V] (A : RelStructure σ V) {m : ℕ}
    (u : Fin m → V) : AtomicType σ m :=
  (fun i j => decide (u i = u j), fun R args => A.relMap R (fun t => u (args t)))

/-- Color tree produced at round `r` of `(d + 1)`-atomic-augmented count-free `d`-WL, capturing
`L^{d+1}(σ)` over finite relational signatures of arbitrary arity. -/
def CFWLColor (σ : RelSignature) (d : ℕ) : ℕ → Type
  | 0 => AtomicType σ d
  | r + 1 => CFWLColor σ d r × Finset (AtomicType σ (d + 1) × (Fin d → CFWLColor σ d r))

instance instDecidableEqCFWLColor (σ : RelSignature) (d : ℕ) :
    (r : ℕ) → DecidableEq (CFWLColor σ d r)
  | 0 => inferInstanceAs (DecidableEq (AtomicType σ d))
  | r + 1 =>
    letI : DecidableEq (CFWLColor σ d r) := instDecidableEqCFWLColor σ d r
    letI : DecidableEq (AtomicType σ (d + 1)) := inferInstance
    letI : DecidableEq (Fin d → CFWLColor σ d r) := inferInstance
    letI : DecidableEq (AtomicType σ (d + 1) × (Fin d → CFWLColor σ d r)) := inferInstance
    inferInstanceAs
      (DecidableEq (CFWLColor σ d r × Finset (AtomicType σ (d + 1) × (Fin d → CFWLColor σ d r))))

instance (σ : RelSignature) (d r : ℕ) : DecidableEq (CFWLColor σ d r) :=
  instDecidableEqCFWLColor σ d r

/-- Round-`r` coloring of `d`-tuples under `(d + 1)`-atomic-augmented count-free `d`-WL. -/
def cfwlColor {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (d : ℕ) : (r : ℕ) → (Fin d → V) → CFWLColor σ d r
  | 0, v => atomicTypeOf A v
  | r + 1, v =>
    letI : DecidableEq (CFWLColor σ d r) := instDecidableEqCFWLColor σ d r
    letI : DecidableEq (AtomicType σ (d + 1)) := inferInstance
    letI : DecidableEq (Fin d → CFWLColor σ d r) := inferInstance
    letI : DecidableEq (AtomicType σ (d + 1) × (Fin d → CFWLColor σ d r)) := inferInstance
    (cfwlColor A d r v,
      Finset.univ.image (fun w : V =>
        (atomicTypeOf A (Fin.snoc v w),
          fun i : Fin d => cfwlColor A d r (Function.update v i w))))

/-- Augmented count-free `d`-WL stabilizes at round `r` on `A` if round `r + 1` induces the same
partition of `V^d` as round `r`. -/
def CFWLStabilizesAt {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (d r : ℕ) : Prop :=
  ∀ u v : Fin d → V,
    cfwlColor A d r u = cfwlColor A d r v →
      cfwlColor A d (r + 1) u = cfwlColor A d (r + 1) v

end TruthMines.CountFreeWeisfeilerLeman
