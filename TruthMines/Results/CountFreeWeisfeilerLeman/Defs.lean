module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import TruthMines.Results.CountFreeWeisfeilerLeman.Statement

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CountFreeWeisfeilerLeman

namespace LFormula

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

end TruthMines.Results.CountFreeWeisfeilerLeman
