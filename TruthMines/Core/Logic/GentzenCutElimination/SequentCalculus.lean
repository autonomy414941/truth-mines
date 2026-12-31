/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.GentzenCutElimination

open FirstOrder FirstOrder.Language

universe u v w w' m

/-!
# Gentzen's Sequent Calculus `G3c=` for First-Order Classical Logic with Equality

This module defines the height-indexed, Kleene-style cut-free sequent calculus `G3c=`
(Gentzen 1935; Kleene 1952; Negri & von Plato 2001, *Structural Proof Theory*, Ch. 6 §6.5)
directly over Mathlib's `FirstOrder.Language` syntax (`L.Term α`, `L.BoundedFormula α k`,
`L.Formula α`) and semantics (`L.Structure`, `Formula.Realize`).

## Main definitions
* `formulaSize`: logical complexity (count of `imp` and `all` connectives), invariant under
  term substitution and bound-variable instantiation.
* `instTerm`: instantiation of the outermost bound variable of `φ : L.BoundedFormula α 1` by
  a term `t : L.Term α`.
* `substHole`: single-hole term context substitution `C.subst (Option.elim' t Term.var)` for
  the left-only equality replacement rules of `G3c=`.
* `Derivable h Γ Δ`: cut-free derivability of sequent `Γ ⇒ Δ` in `G3c=` with height at most `h`.
* `Provable Γ Δ` and `ProvableWithCut Γ Δ`: cut-free and cut-allowing provability.
* `SemanticallyValid Γ Δ`: semantic validity of a sequent across all nonempty `L`-structures
  and variable assignments.

## Main results
* `derivable_mono_height`, `derivable_weak`: height-preserving weakening, exchange, and
  contraction.
* `derivable_subst`, `derivable_relabel`: height-preserving arbitrary term substitution with
  alpha-renaming in `allR`.
* `impL_inv`, `impR_inv`, `allR_inv`: height-preserving inversion lemmas of `G3c=`.
* `soundness_withCut`, `soundness`: soundness of `G3c=` (with and without cut) with respect
  to `FirstOrder.Language.Formula.Realize`.
-/

section SyntaxHelpers

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Convert a term in `α ⊕ Fin 0` to a term in `α`. -/
def termOfFin0 (t : L.Term (α ⊕ Fin 0)) : L.Term α :=
  t.relabel (Sum.elim id Fin.elim0)

/-- Embed a term in `α` into `α ⊕ Fin 0`. -/
def termToFin0 (t : L.Term α) : L.Term (α ⊕ Fin 0) :=
  t.relabel Sum.inl

@[simp]
theorem termOfFin0_termToFin0 (t : L.Term α) : termOfFin0 (termToFin0 t) = t := by
  simp [termOfFin0, termToFin0, Term.relabel_relabel]

@[simp]
theorem termToFin0_termOfFin0 (t : L.Term (α ⊕ Fin 0)) : termToFin0 (termOfFin0 t) = t := by
  rw [termToFin0, termOfFin0, Term.relabel_relabel]
  have h : (Sum.inl ∘ Sum.elim id Fin.elim0 : α ⊕ Fin 0 → α ⊕ Fin 0) = id := by
    funext x
    rcases x with a | i
    · rfl
    · exact i.elim0
  rw [h, Term.relabel_id]

@[simp]
theorem termEqual_termOfFin0 (t₁ t₂ : L.Term (α ⊕ Fin 0)) :
    Term.equal (termOfFin0 t₁) (termOfFin0 t₂) = BoundedFormula.equal t₁ t₂ := by
  change BoundedFormula.equal (termToFin0 (termOfFin0 t₁)) (termToFin0 (termOfFin0 t₂)) = _
  simp

@[simp]
theorem relFormula_termOfFin0 {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin 0)) :
    R.formula (fun i => termOfFin0 (ts i)) = BoundedFormula.rel R ts := by
  change BoundedFormula.rel R (fun i => termToFin0 (termOfFin0 (ts i))) = _
  simp

theorem realize_termOfFin0 {M : Type m} [L.Structure M] (t : L.Term (α ⊕ Fin 0))
    (v : α → M) (xs : Fin 0 → M) :
    (termOfFin0 t).realize v = t.realize (Sum.elim v xs) := by
  rw [termOfFin0, Term.realize_relabel]
  congr 1
  funext x
  rcases x with a | i
  · rfl
  · exact i.elim0

/-- Substitute a term `t` into the unique `none` hole of a term context `C : L.Term (Option γ)`. -/
def substHole {γ : Type*} (C : L.Term (Option γ)) (t : L.Term γ) : L.Term γ :=
  C.subst (Option.elim' t Term.var)

@[simp]
theorem substHole_var_none {γ : Type*} (t : L.Term γ) :
    substHole (Term.var (L := L) (none : Option γ)) t = t :=
  rfl

theorem term_subst_id {γ : Type*} (t : L.Term γ) : t.subst Term.var = t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp [Term.subst, ih]

theorem term_subst_comp {γ₁ γ₂ γ₃ : Type*} (t : L.Term γ₁)
    (σ₁ : γ₁ → L.Term γ₂) (σ₂ : γ₂ → L.Term γ₃) :
    (t.subst σ₁).subst σ₂ = t.subst (fun x => (σ₁ x).subst σ₂) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp [Term.subst, ih]

theorem term_relabel_eq_subst {γ₁ γ₂ : Type*} (f : γ₁ → γ₂) (t : L.Term γ₁) :
    t.relabel f = t.subst (Term.var ∘ f) := by
  induction t with
  | var _ => rfl
  | func fn ts ih =>
    simp [Term.relabel, Term.subst, ih]

theorem term_subst_relabel {γ₁ γ₂ γ₃ : Type*} (t : L.Term γ₁) (f : γ₁ → γ₂)
    (σ : γ₂ → L.Term γ₃) :
    (t.relabel f).subst σ = t.subst (σ ∘ f) := by
  rw [term_relabel_eq_subst, term_subst_comp]
  rfl

theorem term_relabel_subst {γ₁ γ₂ γ₃ : Type*} (t : L.Term γ₁) (σ : γ₁ → L.Term γ₂)
    (f : γ₂ → γ₃) :
    (t.subst σ).relabel f = t.subst (Term.relabel f ∘ σ) := by
  rw [term_relabel_eq_subst, term_subst_comp]
  congr 1
  funext x
  exact (term_relabel_eq_subst f (σ x)).symm

/-- Context substitution commutes with arbitrary simultaneous term substitution. -/
theorem substHole_subst {γ₁ γ₂ : Type*} (C : L.Term (Option γ₁)) (t : L.Term γ₁)
    (τ : γ₁ → L.Term γ₂) :
    (substHole C t).subst τ =
      substHole (C.subst (Option.elim' (Term.var none) (Term.relabel some ∘ τ))) (t.subst τ) := by
  rw [substHole, substHole, term_subst_comp, term_subst_comp]
  congr 1
  funext o
  rcases o with _ | x
  · rfl
  · simp only [Option.elim'_some, Function.comp_apply, Term.subst]
    rw [term_subst_relabel]
    have hcomp : Option.elim' (t.subst τ) (Term.var (L := L)) ∘ some = Term.var := by
      funext y; rfl
    rw [hcomp, term_subst_id]

theorem realize_substHole {γ : Type*} {M : Type m} [L.Structure M]
    (C : L.Term (Option γ)) {t s : L.Term γ} {v : γ → M}
    (hts : t.realize v = s.realize v) :
    (substHole C t).realize v = (substHole C s).realize v := by
  simp only [substHole, Term.realize_subst]
  congr 1
  funext o
  rcases o with _ | x
  · simpa using hts
  · rfl

/-- The set of variables occurring in a term (without requiring `[DecidableEq α]`). -/
def varSet : L.Term α → Set α
  | .var a => {a}
  | .func _ ts => ⋃ i, varSet (ts i)

/-- The set of left-component variables occurring in a term over `α ⊕ β`. -/
def varSetLeft {β : Type*} : L.Term (α ⊕ β) → Set α
  | .var (.inl a) => {a}
  | .var (.inr _) => ∅
  | .func _ ts => ⋃ i, varSetLeft (ts i)

/-- The set of free variables of a bounded formula (without requiring `[DecidableEq α]`). -/
def freeVarSet : ∀ {k : ℕ}, L.BoundedFormula α k → Set α
  | _, .falsum => ∅
  | _, .equal t₁ t₂ => varSetLeft t₁ ∪ varSetLeft t₂
  | _, .rel _ ts => ⋃ i, varSetLeft (ts i)
  | _, .imp φ₁ φ₂ => freeVarSet φ₁ ∪ freeVarSet φ₂
  | _, .all φ => freeVarSet φ

/-- The set of free variables occurring in a list of formulas. -/
def freeVarSetList (Γ : List (L.Formula α)) : Set α :=
  ⋃ φ ∈ Γ, freeVarSet φ

theorem varSet_finite (t : L.Term α) : (varSet t).Finite := by
  induction t with
  | var a => exact Set.finite_singleton a
  | func _ _ ih => exact Set.finite_iUnion ih

theorem varSetLeft_finite {β : Type*} (t : L.Term (α ⊕ β)) : (varSetLeft t).Finite := by
  induction t with
  | var x =>
    rcases x with a | _
    · exact Set.finite_singleton a
    · exact Set.finite_empty
  | func _ _ ih => exact Set.finite_iUnion ih

theorem freeVarSet_finite {k : ℕ} (φ : L.BoundedFormula α k) : (freeVarSet φ).Finite := by
  induction φ with
  | falsum => exact Set.finite_empty
  | equal t₁ t₂ => exact (varSetLeft_finite t₁).union (varSetLeft_finite t₂)
  | rel _ ts => exact Set.finite_iUnion fun i => varSetLeft_finite (ts i)
  | imp _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | all _ ih => exact ih

theorem freeVarSetList_finite (Γ : List (L.Formula α)) : (freeVarSetList Γ).Finite := by
  unfold freeVarSetList
  exact Set.Finite.biUnion Γ.finite_toSet fun φ _ => freeVarSet_finite φ

theorem coe_varFinset_eq_varSet [DecidableEq α] (t : L.Term α) :
    (t.varFinset : Set α) = varSet t := by
  induction t with
  | var a => simp [Term.varFinset, varSet]
  | func _ ts ih =>
    simp [Term.varFinset, varSet, ih]

theorem coe_varFinsetLeft_eq_varSetLeft [DecidableEq α] {β : Type*} (t : L.Term (α ⊕ β)) :
    (t.varFinsetLeft : Set α) = varSetLeft t := by
  induction t with
  | var x =>
    rcases x with a | b <;> simp [Term.varFinsetLeft, varSetLeft]
  | func _ ts ih =>
    simp [Term.varFinsetLeft, varSetLeft, ih]

theorem coe_freeVarFinset_eq_freeVarSet [DecidableEq α] {k : ℕ} (φ : L.BoundedFormula α k) :
    (φ.freeVarFinset : Set α) = freeVarSet φ := by
  induction φ with
  | falsum => simp [BoundedFormula.freeVarFinset, freeVarSet]
  | equal t₁ t₂ =>
    simp [BoundedFormula.freeVarFinset, freeVarSet, coe_varFinsetLeft_eq_varSetLeft]
  | rel _ ts =>
    simp [BoundedFormula.freeVarFinset, freeVarSet, coe_varFinsetLeft_eq_varSetLeft]
  | imp _ _ ih₁ ih₂ =>
    simp [BoundedFormula.freeVarFinset, freeVarSet, ih₁, ih₂]
  | all _ ih =>
    simp [BoundedFormula.freeVarFinset, freeVarSet, ih]

@[simp]
theorem mem_freeVarSetList {x : α} {Γ : List (L.Formula α)} :
    x ∈ freeVarSetList Γ ↔ ∃ φ ∈ Γ, x ∈ freeVarSet φ := by
  simp [freeVarSetList]

theorem freeVarSetList_subset_of_subset {Γ Γ' : List (L.Formula α)} (h : Γ ⊆ Γ') :
    freeVarSetList Γ ⊆ freeVarSetList Γ' := by
  intro x hx
  rcases mem_freeVarSetList.mp hx with ⟨φ, hφ, hxφ⟩
  exact mem_freeVarSetList.mpr ⟨φ, h hφ, hxφ⟩

@[simp]
theorem freeVarSetList_nil : freeVarSetList ([] : List (L.Formula α)) = ∅ := by
  simp [freeVarSetList]

@[simp]
theorem freeVarSetList_cons (φ : L.Formula α) (Γ : List (L.Formula α)) :
    freeVarSetList (φ :: Γ) = freeVarSet φ ∪ freeVarSetList Γ := by
  ext x
  simp [freeVarSetList]

theorem exists_fresh_var [Infinite α] (s : Set α) (hs : s.Finite) : ∃ y : α, y ∉ s :=
  (Set.infinite_univ.sdiff hs).nonempty.imp fun _ hy => hy.2

theorem exists_fresh_var_sequent [Infinite α] (Γ Δ : List (L.Formula α)) :
    ∃ y : α, y ∉ freeVarSetList Γ ∪ freeVarSetList Δ :=
  exists_fresh_var _ ((freeVarSetList_finite Γ).union (freeVarSetList_finite Δ))

theorem term_subst_eq_of_eq_on_varSet {γ₁ γ₂ : Type*} (t : L.Term γ₁)
    {σ₁ σ₂ : γ₁ → L.Term γ₂} (h : ∀ x ∈ varSet t, σ₁ x = σ₂ x) :
    t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var a => exact h a (Set.mem_singleton a)
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i fun x hx => h x (Set.mem_iUnion.mpr ⟨i, hx⟩)

theorem term_subst_eq_of_eq_on_varSetLeft {γ₁ γ₂ δ : Type*} (t : L.Term (γ₁ ⊕ δ))
    {σ₁ σ₂ : γ₁ → L.Term γ₂} (h : ∀ x ∈ varSetLeft t, σ₁ x = σ₂ x) :
    t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ₁) (Term.var ∘ Sum.inr)) =
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ₂) (Term.var ∘ Sum.inr)) := by
  induction t with
  | var x =>
    rcases x with a | b
    · simp only [Term.subst, Sum.elim_inl, Function.comp_apply]
      rw [h a (Set.mem_singleton a)]
    · rfl
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i fun x hx => h x (Set.mem_iUnion.mpr ⟨i, hx⟩)

theorem formula_subst_eq_of_eq_on_freeVarSet {k : ℕ} (φ : L.BoundedFormula α k)
    {σ₁ σ₂ : α → L.Term β} (h : ∀ x ∈ freeVarSet φ, σ₁ x = σ₂ x) :
    φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    congr 1
    · exact term_subst_eq_of_eq_on_varSetLeft t₁ fun x hx => h x (Or.inl hx)
    · exact term_subst_eq_of_eq_on_varSetLeft t₂ fun x hx => h x (Or.inr hx)
  | rel R ts =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    congr 1
    funext i
    exact term_subst_eq_of_eq_on_varSetLeft (ts i) fun x hx => h x (Set.mem_iUnion.mpr ⟨i, hx⟩)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    congr 1
    · exact ih₁ fun x hx => h x (Or.inl hx)
    · exact ih₂ fun x hx => h x (Or.inr hx)
  | all φ ih =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    congr 1
    exact ih h

@[simp]
theorem formula_subst_id {k : ℕ} (φ : L.BoundedFormula α k) :
    φ.subst Term.var = φ := by
  induction φ with
  | falsum => rfl
  | @equal n t₁ t₂ =>
    have hfun : (Sum.elim (Term.relabel Sum.inl ∘ (Term.var : α → L.Term α))
        (Term.var ∘ Sum.inr) : α ⊕ Fin n → L.Term (α ⊕ Fin n)) = Term.var := by
      funext x; rcases x with a | i <;> rfl
    simp [BoundedFormula.subst, BoundedFormula.mapTermRel, hfun, term_subst_id]
  | @rel n l R ts =>
    have hfun : (Sum.elim (Term.relabel Sum.inl ∘ (Term.var : α → L.Term α))
        (Term.var ∘ Sum.inr) : α ⊕ Fin n → L.Term (α ⊕ Fin n)) = Term.var := by
      funext x; rcases x with a | i <;> rfl
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, id_eq, hfun]
    congr 1
    funext i
    exact term_subst_id (ts i)
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel] at ih₁ ih₂ ⊢
    exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all _ ih =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel] at ih ⊢
    exact congrArg BoundedFormula.all ih

theorem formula_subst_comp {γ : Type*} {k : ℕ} (φ : L.BoundedFormula α k)
    (σ₁ : α → L.Term β) (σ₂ : β → L.Term γ) :
    (φ.subst σ₁).subst σ₂ = φ.subst (fun x => (σ₁ x).subst σ₂) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, term_subst_comp]
    congr 1 <;> congr 1 <;> funext x <;> rcases x with a | i
    · simp [term_subst_relabel, term_relabel_subst]
    · rfl
    · simp [term_subst_relabel, term_relabel_subst]
    · rfl
  | rel R ts =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    congr 1
    funext i
    rw [term_subst_comp]
    congr 1
    funext x
    rcases x with a | j
    · simp [term_subst_relabel, term_relabel_subst]
    · rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel] at ih₁ ih₂ ⊢
    exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all _ ih =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel] at ih ⊢
    exact congrArg BoundedFormula.all ih

theorem formula_relabel_eq_subst (f : α → β) (φ : L.Formula α) :
    φ.relabel f = φ.subst (Term.var ∘ f) := by
  have aux : ∀ {k : ℕ} (ψ : L.BoundedFormula α k),
      ψ.relabel (Sum.inl ∘ f) =
        (ψ.subst (Term.var ∘ f)).castLE (Nat.le_of_eq (Nat.zero_add k).symm) := by
    intro k ψ
    induction ψ with
    | falsum => rfl
    | equal t₁ t₂ =>
      simp only [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.mapTermRel,
        BoundedFormula.castLE, term_relabel_eq_subst, term_subst_comp]
      congr 1 <;> congr 1 <;> funext x <;> rcases x with a | i
      · rfl
      · simp [BoundedFormula.relabelAux, Term.subst, Fin.ext_iff]
      · rfl
      · simp [BoundedFormula.relabelAux, Term.subst, Fin.ext_iff]
    | rel R ts =>
      simp only [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.mapTermRel,
        BoundedFormula.castLE, id_eq]
      congr 1
      funext i
      simp only [Function.comp_apply, term_relabel_eq_subst, term_subst_comp]
      congr 1
      funext x
      rcases x with a | j
      · rfl
      · simp [BoundedFormula.relabelAux, Term.subst, Fin.ext_iff]
    | imp _ _ ih₁ ih₂ =>
      simp only [BoundedFormula.relabel_imp, BoundedFormula.subst, BoundedFormula.mapTermRel,
        BoundedFormula.castLE] at ih₁ ih₂ ⊢
      exact congrArg₂ BoundedFormula.imp ih₁ ih₂
    | all _ ih =>
      simp only [BoundedFormula.relabel_all, BoundedFormula.subst, BoundedFormula.mapTermRel,
        BoundedFormula.castLE] at ih ⊢
      exact congrArg BoundedFormula.all ih
  simpa [Formula.relabel] using aux φ

/-- Logical complexity of a bounded formula: the number of `imp` and `all` connectives.
Atomic formulas and `⊥` have size `0`. -/
@[simp]
def formulaSize : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ₁ φ₂ => formulaSize φ₁ + formulaSize φ₂ + 1
  | _, .all φ => formulaSize φ + 1

@[simp]
theorem formulaSize_subst {k : ℕ} (φ : L.BoundedFormula α k) (σ : α → L.Term β) :
    formulaSize (φ.subst σ) = formulaSize φ := by
  induction φ with
  | falsum => rfl
  | equal _ _ => rfl
  | rel _ _ => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change formulaSize (φ₁.subst σ) + formulaSize (φ₂.subst σ) + 1 =
      formulaSize φ₁ + formulaSize φ₂ + 1
    rw [ih₁, ih₂]
  | all φ ih =>
    change formulaSize (φ.subst σ) + 1 = formulaSize φ + 1
    rw [ih]

@[simp]
theorem formulaSize_relabel (f : α → β) (φ : L.Formula α) :
    formulaSize (φ.relabel f) = formulaSize φ := by
  rw [formula_relabel_eq_subst, formulaSize_subst]

/-- Structurally recursive helper for instantiating the outermost bound variable (`0 : Fin (k + 1)`)
of a bounded formula with a free-variable term `t : L.Term α`. Acts as the identity at `n = 0`. -/
def instTermGen (t : L.Term α) : ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α (n - 1)
  | _, .falsum => .falsum
  | 0, .equal t₁ t₂ => .equal t₁ t₂
  | _ + 1, .equal t₁ t₂ =>
      let σ := Sum.elim (Term.var ∘ Sum.inl) (Fin.cases (t.relabel Sum.inl) (Term.var ∘ Sum.inr))
      .equal (t₁.subst σ) (t₂.subst σ)
  | 0, .rel R ts => .rel R ts
  | _ + 1, .rel R ts =>
      let σ := Sum.elim (Term.var ∘ Sum.inl) (Fin.cases (t.relabel Sum.inl) (Term.var ∘ Sum.inr))
      .rel R (fun i => (ts i).subst σ)
  | _, .imp φ₁ φ₂ => .imp (instTermGen t φ₁) (instTermGen t φ₂)
  | 0, .all φ => .all φ
  | _ + 1, .all φ => .all (instTermGen t φ)

/-- Instantiate the outermost bound variable (`0 : Fin (k + 1)`) of a bounded formula with a
free-variable term `t : L.Term α`, shifting inner bound variables down by one. -/
abbrev instTermAux {k : ℕ} (t : L.Term α) (φ : L.BoundedFormula α (k + 1)) :
    L.BoundedFormula α k :=
  instTermGen t φ

/-- Instantiate the sole bound variable of `φ : L.BoundedFormula α 1` with `t : L.Term α`. -/
abbrev instTerm (φ : L.BoundedFormula α 1) (t : L.Term α) : L.Formula α :=
  instTermGen t φ

@[simp]
theorem instTermGen_falsum {n : ℕ} (t : L.Term α) :
    instTermGen t (BoundedFormula.falsum : L.BoundedFormula α n) = BoundedFormula.falsum :=
  rfl

@[simp]
theorem instTermGen_imp {n : ℕ} (t : L.Term α) (φ₁ φ₂ : L.BoundedFormula α n) :
    instTermGen t (φ₁.imp φ₂) = (instTermGen t φ₁).imp (instTermGen t φ₂) :=
  rfl

@[simp]
theorem instTermAux_all {k : ℕ} (t : L.Term α) (φ : L.BoundedFormula α (k + 2)) :
    instTermAux t φ.all = (instTermAux t φ).all :=
  rfl

@[simp]
theorem formulaSize_instTermGen {n : ℕ} (t : L.Term α) (φ : L.BoundedFormula α n) :
    formulaSize (instTermGen t φ) = formulaSize φ := by
  induction φ with
  | falsum => rfl
  | @equal m _ _ => cases m <;> rfl
  | @rel m _ _ _ => cases m <;> rfl
  | imp _ _ ih₁ ih₂ => simp [instTermGen, ih₁, ih₂]
  | @all m _ ih =>
    cases m with
    | zero => rfl
    | succ k => simp [instTermGen, ih]

@[simp]
theorem formulaSize_instTerm (φ : L.BoundedFormula α 1) (t : L.Term α) :
    formulaSize (instTerm φ t) = formulaSize φ :=
  formulaSize_instTermGen t φ

theorem formulaSize_instTerm_lt_all (φ : L.BoundedFormula α 1) (t : L.Term α) :
    formulaSize (instTerm φ t) < formulaSize φ.all := by
  simp

theorem subst_instTermGen {n : ℕ} (t : L.Term α) (φ : L.BoundedFormula α n)
    (σ : α → L.Term β) :
    (instTermGen t φ).subst σ = instTermGen (t.subst σ) (φ.subst σ) := by
  induction φ with
  | falsum => rfl
  | @equal m t₁ t₂ =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [instTermGen, BoundedFormula.subst, BoundedFormula.mapTermRel, term_subst_comp]
      congr 1 <;> congr 1 <;> funext x <;> rcases x with a | i
      · simp only [Sum.elim_inl, Function.comp_apply, Term.subst]
        rw [term_subst_relabel]
        exact term_relabel_eq_subst Sum.inl (σ a)
      · refine Fin.cases ?_ ?_ i
        · simp [term_subst_relabel, term_relabel_subst]
        · intro j; rfl
      · simp only [Sum.elim_inl, Function.comp_apply, Term.subst]
        rw [term_subst_relabel]
        exact term_relabel_eq_subst Sum.inl (σ a)
      · refine Fin.cases ?_ ?_ i
        · simp [term_subst_relabel, term_relabel_subst]
        · intro j; rfl
  | @rel m _ R ts =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [instTermGen, BoundedFormula.subst, BoundedFormula.mapTermRel]
      congr 1
      funext i
      rw [term_subst_comp, term_subst_comp]
      congr 1
      funext x
      rcases x with a | j
      · simp only [Sum.elim_inl, Function.comp_apply, Term.subst]
        rw [term_subst_relabel]
        exact term_relabel_eq_subst Sum.inl (σ a)
      · refine Fin.cases ?_ ?_ j
        · simp [term_subst_relabel, term_relabel_subst]
        · intro r; rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change ((instTermGen t φ₁).subst σ).imp ((instTermGen t φ₂).subst σ) =
      (instTermGen (t.subst σ) (φ₁.subst σ)).imp (instTermGen (t.subst σ) (φ₂.subst σ))
    rw [ih₁, ih₂]
  | @all m φ ih =>
    cases m with
    | zero => rfl
    | succ k =>
      change ((instTermGen t φ).subst σ).all = (instTermGen (t.subst σ) (φ.subst σ)).all
      rw [ih]

theorem subst_instTerm (φ : L.BoundedFormula α 1) (t : L.Term α) (σ : α → L.Term β) :
    (instTerm φ t).subst σ = instTerm (φ.subst σ) (t.subst σ) :=
  subst_instTermGen t φ σ

theorem varSetLeft_subst_inst_subset {k : ℕ} (t : L.Term α)
    (s : L.Term (α ⊕ Fin (k + 1))) :
    varSetLeft
        (s.subst (Sum.elim (Term.var ∘ Sum.inl)
          (Fin.cases (t.relabel Sum.inl) (Term.var ∘ Sum.inr)))) ⊆
      varSetLeft s ∪ varSet t := by
  induction s with
  | var x =>
    rcases x with a | i
    · intro z hz
      exact Or.inl hz
    · refine Fin.cases ?_ ?_ i
      · intro z hz
        right
        clear i
        induction t with
        | var b => exact hz
        | func _ ts ih =>
          rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
          exact Set.mem_iUnion.mpr ⟨j, ih j hj⟩
      · intro j z hz
        exact False.elim hz
  | func _ ts ih =>
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
    rcases ih j hj with h1 | h2
    · exact Or.inl (Set.mem_iUnion.mpr ⟨j, h1⟩)
    · exact Or.inr h2

theorem freeVarSet_instTermGen_subset {n : ℕ} (t : L.Term α) (φ : L.BoundedFormula α n) :
    freeVarSet (instTermGen t φ) ⊆ freeVarSet φ ∪ varSet t := by
  induction φ with
  | falsum => exact Set.empty_subset _
  | @equal m t₁ t₂ =>
    cases m with
    | zero => exact Set.subset_union_left
    | succ k =>
      intro x hx
      rcases hx with h1 | h2
      · rcases varSetLeft_subst_inst_subset t t₁ h1 with ha | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hb
      · rcases varSetLeft_subst_inst_subset t t₂ h2 with ha | hb
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb
  | @rel m _ _ ts =>
    cases m with
    | zero => exact Set.subset_union_left
    | succ k =>
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      rcases varSetLeft_subst_inst_subset t (ts i) hi with ha | hb
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i, ha⟩)
      · exact Or.inr hb
  | imp _ _ ih₁ ih₂ =>
    intro x hx
    rcases hx with h1 | h2
    · rcases ih₁ h1 with ha | hb
      · exact Or.inl (Or.inl ha)
      · exact Or.inr hb
    · rcases ih₂ h2 with ha | hb
      · exact Or.inl (Or.inr ha)
      · exact Or.inr hb
  | @all m _ ih =>
    cases m with
    | zero => exact Set.subset_union_left
    | succ k => exact ih

theorem freeVarSet_instTerm_subset (φ : L.BoundedFormula α 1) (t : L.Term α) :
    freeVarSet (instTerm φ t) ⊆ freeVarSet φ ∪ varSet t :=
  freeVarSet_instTermGen_subset t φ

private theorem fin_snoc_cons {k : ℕ} {M : Type m} (x y : M) (xs : Fin k → M) :
    Fin.snoc (α := fun _ => M) (Fin.cons x xs) y = Fin.cons x (Fin.snoc (α := fun _ => M) xs y) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.snoc]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc]
    · intro r
      simp [Fin.snoc]
      rfl

theorem realize_instTermAux {M : Type m} [L.Structure M] {k : ℕ}
    (t : L.Term α) (φ : L.BoundedFormula α (k + 1)) (v : α → M) (xs : Fin k → M) :
    (instTermAux t φ).Realize v xs ↔ φ.Realize v (Fin.cons (t.realize v) xs) := by
  have main : ∀ {n : ℕ} (ψ : L.BoundedFormula α n) {k : ℕ} (hn : n = k + 1) (xs : Fin k → M),
      (instTermGen t ψ).Realize v (xs ∘ Fin.cast (by omega)) ↔
        ψ.Realize v (Fin.cons (t.realize v) xs ∘ Fin.cast hn) := by
    intro n ψ
    induction ψ with
    | falsum => intro _ _ _; rfl
    | @equal r t₁ t₂ =>
      intro k hn xs
      subst hn
      have hfun : ∀ (s : L.Term (α ⊕ Fin (k + 1))),
          (s.subst (Sum.elim (Term.var ∘ Sum.inl)
            (Fin.cases (t.relabel Sum.inl) (Term.var ∘ Sum.inr)))).realize (Sum.elim v xs) =
          s.realize (Sum.elim v (Fin.cons (t.realize v) xs)) := by
        intro s
        rw [Term.realize_subst]
        congr 1
        funext x
        rcases x with a | i
        · rfl
        · refine Fin.cases ?_ ?_ i
          · simp [Term.realize_relabel]
          · intro j; rfl
      simp [instTermGen, BoundedFormula.Realize, hfun]
    | @rel r _ R ts =>
      intro k hn xs
      subst hn
      have hfun : ∀ (s : L.Term (α ⊕ Fin (k + 1))),
          (s.subst (Sum.elim (Term.var ∘ Sum.inl)
            (Fin.cases (t.relabel Sum.inl) (Term.var ∘ Sum.inr)))).realize (Sum.elim v xs) =
          s.realize (Sum.elim v (Fin.cons (t.realize v) xs)) := by
        intro s
        rw [Term.realize_subst]
        congr 1
        funext x
        rcases x with a | i
        · rfl
        · refine Fin.cases ?_ ?_ i
          · simp [Term.realize_relabel]
          · intro j; rfl
      simp [instTermGen, BoundedFormula.Realize, hfun]
    | imp _ _ ih₁ ih₂ =>
      intro k hn xs
      subst hn
      simp only [instTermGen, BoundedFormula.Realize]
      exact imp_congr (ih₁ rfl xs) (ih₂ rfl xs)
    | @all r ψ ih =>
      intro k hn xs
      subst hn
      simp only [instTermGen, BoundedFormula.Realize]
      constructor <;> intro h y
      · have hy := (ih rfl (Fin.snoc (α := fun _ => M) xs y)).mp (h y)
        simpa [fin_snoc_cons] using hy
      · have hy : ψ.Realize v (Fin.cons (t.realize v) (Fin.snoc (α := fun _ => M) xs y)) := by
          rw [← fin_snoc_cons]
          exact h y
        exact (ih rfl (Fin.snoc (α := fun _ => M) xs y)).mpr hy
  simpa using main φ rfl xs

theorem realize_instTerm {M : Type m} [L.Structure M]
    (φ : L.BoundedFormula α 1) (t : L.Term α) (v : α → M) :
    (instTerm φ t).Realize v ↔ φ.Realize v (Fin.snoc (α := fun _ => M) default (t.realize v)) := by
  have hcons : Fin.cons (t.realize v) (default : Fin 0 → M) =
      Fin.snoc (α := fun _ => M) default (t.realize v) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
  rw [Formula.Realize, realize_instTermAux, hcons]

theorem term_realize_eq_of_eq_on_varSetLeft {M : Type m} [L.Structure M] {k : ℕ}
    (t : L.Term (α ⊕ Fin k)) {v₁ v₂ : α → M} {xs : Fin k → M}
    (h : ∀ x ∈ varSetLeft t, v₁ x = v₂ x) :
    t.realize (Sum.elim v₁ xs) = t.realize (Sum.elim v₂ xs) := by
  induction t with
  | var x =>
    rcases x with a | i
    · exact h a (Set.mem_singleton a)
    · rfl
  | func f ts ih =>
    simp only [Term.realize]
    congr 1
    funext i
    exact ih i fun x hx => h x (Set.mem_iUnion.mpr ⟨i, hx⟩)

theorem realize_eq_of_eq_on_freeVarSet {M : Type m} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula α k) {v₁ v₂ : α → M} {xs : Fin k → M}
    (h : ∀ x ∈ freeVarSet φ, v₁ x = v₂ x) :
    φ.Realize v₁ xs ↔ φ.Realize v₂ xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize]
    rw [term_realize_eq_of_eq_on_varSetLeft t₁ fun x hx => h x (Or.inl hx),
        term_realize_eq_of_eq_on_varSetLeft t₂ fun x hx => h x (Or.inr hx)]
  | rel R ts =>
    simp only [BoundedFormula.Realize]
    have hts : (fun i => (ts i).realize (Sum.elim v₁ xs)) =
        (fun i => (ts i).realize (Sum.elim v₂ xs)) := by
      funext i
      exact term_realize_eq_of_eq_on_varSetLeft (ts i) fun x hx => h x (Set.mem_iUnion.mpr ⟨i, hx⟩)
    rw [hts]
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize]
    rw [ih₁ fun x hx => h x (Or.inl hx), ih₂ fun x hx => h x (Or.inr hx)]
  | all _ ih =>
    simp only [BoundedFormula.Realize]
    exact forall_congr' fun y => ih h

end SyntaxHelpers

section SequentCalculusDef

variable {L : Language.{u, v}} {α : Type w}

/-- Height-indexed, cut-free sequent calculus `G3c=` for first-order classical logic with
equality (Kleene-style principal-formula retention; Negri & von Plato 2001, Ch. 6 §6.5).
Principal formulas are referenced via list membership `∈`, making weakening, exchange, and
contraction simultaneously height-preserving (`derivable_weak`). -/
inductive Derivable : ℕ → List (L.Formula α) → List (L.Formula α) → Prop
  | ax_rel {h : ℕ} {Γ Δ : List (L.Formula α)} {k : ℕ} (R : L.Relations k)
      (ts : Fin k → L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.rel R ts ∈ Γ) (hR : BoundedFormula.rel R ts ∈ Δ) :
      Derivable h Γ Δ
  | ax_eq {h : ℕ} {Γ Δ : List (L.Formula α)} (t₁ t₂ : L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.equal t₁ t₂ ∈ Γ) (hR : BoundedFormula.equal t₁ t₂ ∈ Δ) :
      Derivable h Γ Δ
  | botL {h : ℕ} {Γ Δ : List (L.Formula α)}
      (hL : BoundedFormula.falsum ∈ Γ) :
      Derivable h Γ Δ
  | impL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hL : BoundedFormula.imp φ ψ ∈ Γ)
      (d₁ : Derivable h Γ (φ :: Δ))
      (d₂ : Derivable h (ψ :: Γ) Δ) :
      Derivable (h + 1) Γ Δ
  | impR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hR : BoundedFormula.imp φ ψ ∈ Δ)
      (d : Derivable h (φ :: Γ) (ψ :: Δ)) :
      Derivable (h + 1) Γ Δ
  | allL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (t : L.Term α)
      (hL : BoundedFormula.all φ ∈ Γ)
      (d : Derivable h (instTerm φ t :: Γ) Δ) :
      Derivable (h + 1) Γ Δ
  | allR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (y : α)
      (hR : BoundedFormula.all φ ∈ Δ)
      (hfresh : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ)
      (d : Derivable h Γ (instTerm φ (Term.var y) :: Δ)) :
      Derivable (h + 1) Γ Δ
  | eqRefl {h : ℕ} {Γ Δ : List (L.Formula α)} (t : L.Term (α ⊕ Fin 0))
      (d : Derivable h (BoundedFormula.equal t t :: Γ) Δ) :
      Derivable (h + 1) Γ Δ
  | eqReplEqL {h : ℕ} {Γ Δ : List (L.Formula α)}
      (t s u : L.Term (α ⊕ Fin 0)) (C : L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.equal (substHole C t) u ∈ Γ)
      (d : Derivable h (BoundedFormula.equal (substHole C s) u :: Γ) Δ) :
      Derivable (h + 1) Γ Δ
  | eqReplEqR {h : ℕ} {Γ Δ : List (L.Formula α)}
      (t s u : L.Term (α ⊕ Fin 0)) (C : L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.equal u (substHole C t) ∈ Γ)
      (d : Derivable h (BoundedFormula.equal u (substHole C s) :: Γ) Δ) :
      Derivable (h + 1) Γ Δ
  | eqReplRel {h : ℕ} {Γ Δ : List (L.Formula α)} {k : ℕ}
      (R : L.Relations k) (t s : L.Term (α ⊕ Fin 0))
      (Cs : Fin k → L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.rel R (fun i => substHole (Cs i) t) ∈ Γ)
      (d : Derivable h (BoundedFormula.rel R (fun i => substHole (Cs i) s) :: Γ) Δ) :
      Derivable (h + 1) Γ Δ

/-- Cut-free provability in `G3c=`. -/
def Provable (Γ Δ : List (L.Formula α)) : Prop :=
  ∃ h : ℕ, Derivable h Γ Δ

/-- Provability in `G3c=` extended with the explicit `cut` rule. -/
inductive ProvableWithCut : List (L.Formula α) → List (L.Formula α) → Prop
  | ax_rel {Γ Δ : List (L.Formula α)} {k : ℕ} (R : L.Relations k)
      (ts : Fin k → L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.rel R ts ∈ Γ) (hR : BoundedFormula.rel R ts ∈ Δ) :
      ProvableWithCut Γ Δ
  | ax_eq {Γ Δ : List (L.Formula α)} (t₁ t₂ : L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.equal t₁ t₂ ∈ Γ) (hR : BoundedFormula.equal t₁ t₂ ∈ Δ) :
      ProvableWithCut Γ Δ
  | botL {Γ Δ : List (L.Formula α)}
      (hL : BoundedFormula.falsum ∈ Γ) :
      ProvableWithCut Γ Δ
  | impL {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hL : BoundedFormula.imp φ ψ ∈ Γ)
      (d₁ : ProvableWithCut Γ (φ :: Δ))
      (d₂ : ProvableWithCut (ψ :: Γ) Δ) :
      ProvableWithCut Γ Δ
  | impR {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hR : BoundedFormula.imp φ ψ ∈ Δ)
      (d : ProvableWithCut (φ :: Γ) (ψ :: Δ)) :
      ProvableWithCut Γ Δ
  | allL {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (t : L.Term α)
      (hL : BoundedFormula.all φ ∈ Γ)
      (d : ProvableWithCut (instTerm φ t :: Γ) Δ) :
      ProvableWithCut Γ Δ
  | allR {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (y : α)
      (hR : BoundedFormula.all φ ∈ Δ)
      (hfresh : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ)
      (d : ProvableWithCut Γ (instTerm φ (Term.var y) :: Δ)) :
      ProvableWithCut Γ Δ
  | eqRefl {Γ Δ : List (L.Formula α)} (t : L.Term (α ⊕ Fin 0))
      (d : ProvableWithCut (BoundedFormula.equal t t :: Γ) Δ) :
      ProvableWithCut Γ Δ
  | eqReplEqL {Γ Δ : List (L.Formula α)}
      (t s u : L.Term (α ⊕ Fin 0)) (C : L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.equal (substHole C t) u ∈ Γ)
      (d : ProvableWithCut (BoundedFormula.equal (substHole C s) u :: Γ) Δ) :
      ProvableWithCut Γ Δ
  | eqReplEqR {Γ Δ : List (L.Formula α)}
      (t s u : L.Term (α ⊕ Fin 0)) (C : L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.equal u (substHole C t) ∈ Γ)
      (d : ProvableWithCut (BoundedFormula.equal u (substHole C s) :: Γ) Δ) :
      ProvableWithCut Γ Δ
  | eqReplRel {Γ Δ : List (L.Formula α)} {k : ℕ}
      (R : L.Relations k) (t s : L.Term (α ⊕ Fin 0))
      (Cs : Fin k → L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.rel R (fun i => substHole (Cs i) t) ∈ Γ)
      (d : ProvableWithCut (BoundedFormula.rel R (fun i => substHole (Cs i) s) :: Γ) Δ) :
      ProvableWithCut Γ Δ
  | cut {Γ Δ : List (L.Formula α)} (φ : L.Formula α)
      (d₁ : ProvableWithCut Γ (φ :: Δ))
      (d₂ : ProvableWithCut (φ :: Γ) Δ) :
      ProvableWithCut Γ Δ

theorem Derivable.toWithCut {h : ℕ} {Γ Δ : List (L.Formula α)} (d : Derivable h Γ Δ) :
    ProvableWithCut Γ Δ := by
  induction d with
  | ax_rel R ts hL hR => exact .ax_rel R ts hL hR
  | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ hL hR
  | botL hL => exact .botL hL
  | impL hL _ _ ih₁ ih₂ => exact .impL hL ih₁ ih₂
  | impR hR _ ih => exact .impR hR ih
  | allL t hL _ ih => exact .allL t hL ih
  | allR y hR hfresh _ ih => exact .allR y hR hfresh ih
  | eqRefl t _ ih => exact .eqRefl t ih
  | eqReplEqL t s u C heq hctx _ ih => exact .eqReplEqL t s u C heq hctx ih
  | eqReplEqR t s u C heq hctx _ ih => exact .eqReplEqR t s u C heq hctx ih
  | eqReplRel R t s Cs heq hctx _ ih => exact .eqReplRel R t s Cs heq hctx ih

theorem Provable.toWithCut {Γ Δ : List (L.Formula α)} (h : Provable Γ Δ) :
    ProvableWithCut Γ Δ :=
  let ⟨_, d⟩ := h
  d.toWithCut

end SequentCalculusDef

section StructuralAndInversion

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Derivation height is monotone: any derivation of height `h₁` is valid at height `h₂ ≥ h₁`. -/
theorem derivable_mono_height {h₁ h₂ : ℕ} {Γ Δ : List (L.Formula α)}
    (hle : h₁ ≤ h₂) (d : Derivable h₁ Γ Δ) : Derivable h₂ Γ Δ := by
  induction d generalizing h₂ with
  | ax_rel R ts hL hR => exact .ax_rel R ts hL hR
  | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ hL hR
  | botL hL => exact .botL hL
  | impL hL _ _ ih₁ ih₂ =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .impL hL (ih₁ (Nat.le_of_succ_le_succ hle)) (ih₂ (Nat.le_of_succ_le_succ hle))
  | impR hR _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .impR hR (ih (Nat.le_of_succ_le_succ hle))
  | allL t hL _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .allL t hL (ih (Nat.le_of_succ_le_succ hle))
  | allR y hR hfresh _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .allR y hR hfresh (ih (Nat.le_of_succ_le_succ hle))
  | eqRefl t _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .eqRefl t (ih (Nat.le_of_succ_le_succ hle))
  | eqReplEqL t s u C heq hctx _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .eqReplEqL t s u C heq hctx (ih (Nat.le_of_succ_le_succ hle))
  | eqReplEqR t s u C heq hctx _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .eqReplEqR t s u C heq hctx (ih (Nat.le_of_succ_le_succ hle))
  | eqReplRel R t s Cs heq hctx _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .eqReplRel R t s Cs heq hctx (ih (Nat.le_of_succ_le_succ hle))

private theorem list_cons_subset_cons {γ : Type*} {a : γ} {l₁ l₂ : List γ} (h : l₁ ⊆ l₂) :
    (a :: l₁) ⊆ (a :: l₂) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h hx')

private theorem list_swap_subset {γ : Type*} (a b : γ) (l : List γ) :
    (a :: b :: l) ⊆ (b :: a :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx' with rfl | hx''
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'')

private theorem list_dup_subset {γ : Type*} (a : γ) (l : List γ) :
    (a :: a :: l) ⊆ (a :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · exact hx'

/-- Height-preserving arbitrary term substitution across variable types `α → L.Term β`, with
alpha-renaming of eigenvariables in `allR`. Requires `[Infinite β]` to pick fresh eigenvariables
in the target variable type. -/
theorem derivable_subst [Infinite β] {h : ℕ} {Γ Δ : List (L.Formula α)}
    (d : Derivable h Γ Δ) (σ : α → L.Term β) :
    Derivable h (Γ.map (·.subst σ)) (Δ.map (·.subst σ)) := by
  induction d generalizing σ with
  | ax_rel R ts hL hR =>
    exact .ax_rel R _ (List.mem_map_of_mem hL) (List.mem_map_of_mem hR)
  | ax_eq t₁ t₂ hL hR =>
    exact .ax_eq _ _ (List.mem_map_of_mem hL) (List.mem_map_of_mem hR)
  | botL hL =>
    exact .botL (List.mem_map_of_mem hL)
  | impL hL _ _ ih₁ ih₂ =>
    exact .impL (List.mem_map_of_mem hL) (ih₁ σ) (ih₂ σ)
  | impR hR _ ih =>
    exact .impR (List.mem_map_of_mem hR) (ih σ)
  | @allL h' Γ' Δ' φ t hL _ ih =>
    have hsub := ih σ
    rw [List.map_cons, subst_instTerm] at hsub
    exact .allL (t.subst σ) (List.mem_map_of_mem hL) hsub
  | @allR h' Γ' Δ' φ y hR hfresh _ ih =>
    classical
    obtain ⟨z, hz⟩ := exists_fresh_var_sequent (Γ'.map (·.subst σ)) (Δ'.map (·.subst σ))
    let σ' : α → L.Term β := fun x => if x = y then Term.var z else σ x
    have hΓeq : Γ'.map (·.subst σ') = Γ'.map (·.subst σ) := by
      refine List.map_congr_left fun ψ hψ => formula_subst_eq_of_eq_on_freeVarSet ψ fun x hx => ?_
      have hxy : x ≠ y := by
        intro hxy; subst hxy
        exact hfresh (Or.inl (mem_freeVarSetList.mpr ⟨ψ, hψ, hx⟩))
      simp [σ', hxy]
    have hΔeq : Δ'.map (·.subst σ') = Δ'.map (·.subst σ) := by
      refine List.map_congr_left fun ψ hψ => formula_subst_eq_of_eq_on_freeVarSet ψ fun x hx => ?_
      have hxy : x ≠ y := by
        intro hxy; subst hxy
        exact hfresh (Or.inr (mem_freeVarSetList.mpr ⟨ψ, hψ, hx⟩))
      simp [σ', hxy]
    have hφeq : φ.subst σ' = φ.subst σ := by
      refine formula_subst_eq_of_eq_on_freeVarSet φ fun x hx => ?_
      have hxy : x ≠ y := by
        intro hxy; subst hxy
        exact hfresh (Or.inr (mem_freeVarSetList.mpr ⟨φ.all, hR, hx⟩))
      simp [σ', hxy]
    have hsub := ih σ'
    rw [List.map_cons, subst_instTerm, hΓeq, hΔeq, hφeq] at hsub
    have hyz : (Term.var (L := L) y).subst σ' = Term.var z := by simp [σ', Term.subst]
    rw [hyz] at hsub
    exact .allR z (List.mem_map_of_mem hR) hz hsub
  | eqRefl t _ ih =>
    exact .eqRefl _ (ih σ)
  | @eqReplEqL h' Γ' Δ' t s u C heq hctx _ ih =>
    let τ : α ⊕ Fin 0 → L.Term (β ⊕ Fin 0) :=
      Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)
    let C' : L.Term (Option (β ⊕ Fin 0)) :=
      C.subst (Option.elim' (Term.var none) (Term.relabel some ∘ τ))
    have heq' : BoundedFormula.equal (t.subst τ) (s.subst τ) ∈ Γ'.map (·.subst σ) :=
      List.mem_map_of_mem heq
    have hctx' : BoundedFormula.equal (substHole C' (t.subst τ)) (u.subst τ) ∈
        Γ'.map (·.subst σ) := by
      rw [← substHole_subst C t τ]
      exact List.mem_map_of_mem hctx
    have hd' := ih σ
    rw [List.map_cons] at hd'
    change Derivable h'
      (BoundedFormula.equal ((substHole C s).subst τ) (u.subst τ) :: Γ'.map (·.subst σ))
      (Δ'.map (·.subst σ)) at hd'
    rw [substHole_subst C s τ] at hd'
    exact .eqReplEqL (t.subst τ) (s.subst τ) (u.subst τ) C' heq' hctx' hd'
  | @eqReplEqR h' Γ' Δ' t s u C heq hctx _ ih =>
    let τ : α ⊕ Fin 0 → L.Term (β ⊕ Fin 0) :=
      Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)
    let C' : L.Term (Option (β ⊕ Fin 0)) :=
      C.subst (Option.elim' (Term.var none) (Term.relabel some ∘ τ))
    have heq' : BoundedFormula.equal (t.subst τ) (s.subst τ) ∈ Γ'.map (·.subst σ) :=
      List.mem_map_of_mem heq
    have hctx' : BoundedFormula.equal (u.subst τ) (substHole C' (t.subst τ)) ∈
        Γ'.map (·.subst σ) := by
      rw [← substHole_subst C t τ]
      exact List.mem_map_of_mem hctx
    have hd' := ih σ
    rw [List.map_cons] at hd'
    change Derivable h'
      (BoundedFormula.equal (u.subst τ) ((substHole C s).subst τ) :: Γ'.map (·.subst σ))
      (Δ'.map (·.subst σ)) at hd'
    rw [substHole_subst C s τ] at hd'
    exact .eqReplEqR (t.subst τ) (s.subst τ) (u.subst τ) C' heq' hctx' hd'
  | @eqReplRel h' Γ' Δ' k R t s Cs heq hctx _ ih =>
    let τ : α ⊕ Fin 0 → L.Term (β ⊕ Fin 0) :=
      Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)
    let Cs' : Fin k → L.Term (Option (β ⊕ Fin 0)) :=
      fun i => (Cs i).subst (Option.elim' (Term.var none) (Term.relabel some ∘ τ))
    have heq' : BoundedFormula.equal (t.subst τ) (s.subst τ) ∈ Γ'.map (·.subst σ) :=
      List.mem_map_of_mem heq
    have hctx' : BoundedFormula.rel R (fun i => substHole (Cs' i) (t.subst τ)) ∈
        Γ'.map (·.subst σ) := by
      have hfun : (fun i => substHole (Cs' i) (t.subst τ)) =
          (fun i => (substHole (Cs i) t).subst τ) := by
        funext i; exact (substHole_subst (Cs i) t τ).symm
      rw [hfun]
      exact List.mem_map_of_mem hctx
    have hd' := ih σ
    rw [List.map_cons] at hd'
    change Derivable h'
      (BoundedFormula.rel R (fun i => (substHole (Cs i) s).subst τ) :: Γ'.map (·.subst σ))
      (Δ'.map (·.subst σ)) at hd'
    have hfun : (fun i => (substHole (Cs i) s).subst τ) =
        (fun i => substHole (Cs' i) (s.subst τ)) := by
      funext i; exact substHole_subst (Cs i) s τ
    rw [hfun] at hd'
    exact .eqReplRel R (t.subst τ) (s.subst τ) Cs' heq' hctx' hd'

/-- Height-preserving relabeling of free variables along an arbitrary function `f : α → β`. -/
theorem derivable_relabel [Infinite β] {h : ℕ} {Γ Δ : List (L.Formula α)}
    (d : Derivable h Γ Δ) (f : α → β) :
    Derivable h (Γ.map (Formula.relabel f)) (Δ.map (Formula.relabel f)) := by
  have h1 : Γ.map (Formula.relabel f) = Γ.map (·.subst (Term.var ∘ f)) :=
    List.map_congr_left fun φ _ => formula_relabel_eq_subst f φ
  have h2 : Δ.map (Formula.relabel f) = Δ.map (·.subst (Term.var ∘ f)) :=
    List.map_congr_left fun φ _ => formula_relabel_eq_subst f φ
  rw [h1, h2]
  exact derivable_subst d (Term.var ∘ f)

/-- Height-preserving instantiation of a fresh eigenvariable `y` by an arbitrary term `t`. -/
theorem derivable_subst_fresh [Infinite α] {h : ℕ} {Γ Δ : List (L.Formula α)}
    {φ : L.BoundedFormula α 1} {y : α} (t : L.Term α)
    (hfresh : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ ∪ freeVarSet φ)
    (d : Derivable h Γ (instTerm φ (Term.var y) :: Δ)) :
    Derivable h Γ (instTerm φ t :: Δ) := by
  classical
  let σ : α → L.Term α := fun x => if x = y then t else Term.var x
  have hΓeq : Γ.map (·.subst σ) = Γ := by
    have : Γ.map (·.subst σ) = Γ.map id := by
      refine List.map_congr_left fun ψ hψ => ?_
      rw [formula_subst_eq_of_eq_on_freeVarSet ψ (σ₂ := Term.var)]
      · exact formula_subst_id ψ
      · intro x hx
        have hxy : x ≠ y := by
          intro hxy; subst hxy
          exact hfresh (Or.inl (Or.inl (mem_freeVarSetList.mpr ⟨ψ, hψ, hx⟩)))
        simp [σ, hxy]
    simpa using this
  have hΔeq : Δ.map (·.subst σ) = Δ := by
    have : Δ.map (·.subst σ) = Δ.map id := by
      refine List.map_congr_left fun ψ hψ => ?_
      rw [formula_subst_eq_of_eq_on_freeVarSet ψ (σ₂ := Term.var)]
      · exact formula_subst_id ψ
      · intro x hx
        have hxy : x ≠ y := by
          intro hxy; subst hxy
          exact hfresh (Or.inl (Or.inr (mem_freeVarSetList.mpr ⟨ψ, hψ, hx⟩)))
        simp [σ, hxy]
    simpa using this
  have hφeq : φ.subst σ = φ := by
    rw [formula_subst_eq_of_eq_on_freeVarSet φ (σ₂ := Term.var)]
    · exact formula_subst_id φ
    · intro x hx
      have hxy : x ≠ y := by
        intro hxy; subst hxy
        exact hfresh (Or.inr hx)
      simp [σ, hxy]
  have hsub := derivable_subst d σ
  rw [List.map_cons, subst_instTerm, hΓeq, hΔeq, hφeq] at hsub
  have hyt : (Term.var (L := L) y).subst σ = t := by simp [σ, Term.subst]
  rw [hyt] at hsub
  exact hsub

/-- Height-preserving structural rule: subsumes weakening, exchange, and contraction
simultaneously whenever `Γ ⊆ Γ'` and `Δ ⊆ Δ'`. -/
theorem derivable_weak [Infinite α] {h : ℕ} {Γ Δ Γ' Δ' : List (L.Formula α)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (d : Derivable h Γ Δ) : Derivable h Γ' Δ' := by
  induction h generalizing Γ Δ Γ' Δ' with
  | zero =>
    cases d with
    | ax_rel R ts hL hR => exact .ax_rel R ts (hΓ hL) (hΔ hR)
    | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ (hΓ hL) (hΔ hR)
    | botL hL => exact .botL (hΓ hL)
  | succ h ih =>
    cases d with
    | ax_rel R ts hL hR => exact .ax_rel R ts (hΓ hL) (hΔ hR)
    | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ (hΓ hL) (hΔ hR)
    | botL hL => exact .botL (hΓ hL)
    | impL hL d₁ d₂ =>
      exact .impL (hΓ hL) (ih hΓ (list_cons_subset_cons hΔ) d₁)
        (ih (list_cons_subset_cons hΓ) hΔ d₂)
    | impR hR d =>
      exact .impR (hΔ hR) (ih (list_cons_subset_cons hΓ) (list_cons_subset_cons hΔ) d)
    | allL t hL d =>
      exact .allL t (hΓ hL) (ih (list_cons_subset_cons hΓ) hΔ d)
    | @allR _ _ _ φ y hR hfresh d =>
      obtain ⟨z, hz⟩ := exists_fresh_var_sequent Γ' Δ'
      have hfresh' : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ ∪ freeVarSet φ := by
        rintro ((h1 | h2) | h3)
        · exact hfresh (Or.inl h1)
        · exact hfresh (Or.inr h2)
        · exact hfresh (Or.inr (mem_freeVarSetList.mpr ⟨φ.all, hR, h3⟩))
      have hd_ren := derivable_subst_fresh (Term.var z) hfresh' d
      exact .allR z (hΔ hR) hz (ih hΓ (list_cons_subset_cons hΔ) hd_ren)
    | eqRefl t d =>
      exact .eqRefl t (ih (list_cons_subset_cons hΓ) hΔ d)
    | eqReplEqL t s u C heq hctx d =>
      exact .eqReplEqL t s u C (hΓ heq) (hΓ hctx) (ih (list_cons_subset_cons hΓ) hΔ d)
    | eqReplEqR t s u C heq hctx d =>
      exact .eqReplEqR t s u C (hΓ heq) (hΓ hctx) (ih (list_cons_subset_cons hΓ) hΔ d)
    | eqReplRel R t s Cs heq hctx d =>
      exact .eqReplRel R t s Cs (hΓ heq) (hΓ hctx) (ih (list_cons_subset_cons hΓ) hΔ d)

theorem Provable.weak [Infinite α] {Γ Δ Γ' Δ' : List (L.Formula α)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (h : Provable Γ Δ) : Provable Γ' Δ' :=
  let ⟨n, d⟩ := h
  ⟨n, derivable_weak hΓ hΔ d⟩

/-- Height-preserving left-implication inversion (`impL_inv`) in `G3c=`. -/
theorem impL_inv [Infinite α] {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
    (d : Derivable h (BoundedFormula.imp φ ψ :: Γ) Δ) :
    Derivable h Γ (φ :: Δ) ∧ Derivable h (ψ :: Γ) Δ := by
  induction h generalizing Γ Δ with
  | zero =>
    cases d with
    | ax_rel R ts hL hR =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.ax_rel R ts hL' (List.mem_cons_of_mem _ hR),
               .ax_rel R ts (List.mem_cons_of_mem _ hL') hR⟩
    | ax_eq t₁ t₂ hL hR =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.ax_eq t₁ t₂ hL' (List.mem_cons_of_mem _ hR),
               .ax_eq t₁ t₂ (List.mem_cons_of_mem _ hL') hR⟩
    | botL hL =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.botL hL', .botL (List.mem_cons_of_mem _ hL')⟩
  | succ h ih =>
    cases d with
    | ax_rel R ts hL hR =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.ax_rel R ts hL' (List.mem_cons_of_mem _ hR),
               .ax_rel R ts (List.mem_cons_of_mem _ hL') hR⟩
    | ax_eq t₁ t₂ hL hR =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.ax_eq t₁ t₂ hL' (List.mem_cons_of_mem _ hR),
               .ax_eq t₁ t₂ (List.mem_cons_of_mem _ hL') hR⟩
    | botL hL =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.botL hL', .botL (List.mem_cons_of_mem _ hL')⟩
    | @impL _ _ _ χ₁ χ₂ hL d₁ d₂ =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
        have h1 := (ih d₁).1
        have h1' := derivable_weak (List.Subset.refl _) (list_dup_subset φ Δ) h1
        have h2 := (ih (derivable_weak (list_swap_subset ψ (φ.imp ψ) Γ) (List.Subset.refl _) d₂)).2
        have h2' := derivable_weak (list_dup_subset ψ Γ) (List.Subset.refl _) h2
        exact ⟨derivable_mono_height (Nat.le_succ h) h1',
               derivable_mono_height (Nat.le_succ h) h2'⟩
      · have ⟨ha1, hb1⟩ := ih d₁
        have ⟨ha2, hb2⟩ := ih (derivable_weak (list_swap_subset χ₂ (φ.imp ψ) Γ) (List.Subset.refl _) d₂)
        exact ⟨.impL hL' (derivable_weak (List.Subset.refl _) (list_swap_subset φ χ₁ Δ) ha1) ha2,
               .impL (List.mem_cons_of_mem _ hL') hb1
                 (derivable_weak (list_swap_subset ψ χ₂ Γ) (List.Subset.refl _) hb2)⟩
    | @impR _ _ _ χ₁ χ₂ hR d =>
      have ⟨ha, hb⟩ := ih (derivable_weak (list_swap_subset χ₁ (φ.imp ψ) Γ) (List.Subset.refl _) d)
      exact ⟨.impR (List.mem_cons_of_mem _ hR)
               (derivable_weak (List.Subset.refl _) (list_swap_subset φ χ₂ Δ) ha),
             .impR hR (derivable_weak (list_swap_subset ψ χ₁ Γ) (List.Subset.refl _) hb)⟩
    | @allL _ _ _ χ t hL d =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · have ⟨ha, hb⟩ := ih (derivable_weak (list_swap_subset (instTerm χ t) (φ.imp ψ) Γ) (List.Subset.refl _) d)
        exact ⟨.allL t hL' ha,
               .allL t (List.mem_cons_of_mem _ hL')
                 (derivable_weak (list_swap_subset ψ (instTerm χ t) Γ) (List.Subset.refl _) hb)⟩
    | @allR _ _ _ χ y hR hfresh d =>
      have ⟨ha, hb⟩ := ih d
      have hfresh₁ : y ∉ freeVarSetList Γ ∪ freeVarSetList (φ :: Δ) := by
        simp only [Set.mem_union, freeVarSetList_cons] at hfresh ⊢
        rintro (h1 | h2 | h3)
        · exact hfresh (Or.inl (Or.inr h1))
        · exact hfresh (Or.inl (Or.inl (Or.inl h2)))
        · exact hfresh (Or.inr h3)
      have hfresh₂ : y ∉ freeVarSetList (ψ :: Γ) ∪ freeVarSetList Δ := by
        simp only [Set.mem_union, freeVarSetList_cons] at hfresh ⊢
        rintro ((h1 | h2) | h3)
        · exact hfresh (Or.inl (Or.inl (Or.inr h1)))
        · exact hfresh (Or.inl (Or.inr h2))
        · exact hfresh (Or.inr h3)
      exact ⟨.allR y (List.mem_cons_of_mem _ hR) hfresh₁
               (derivable_weak (List.Subset.refl _) (list_swap_subset φ (instTerm χ (Term.var y)) Δ) ha),
             .allR y hR hfresh₂ hb⟩
    | eqRefl t d =>
      have ⟨ha, hb⟩ := ih (derivable_weak (list_swap_subset (BoundedFormula.equal t t) (φ.imp ψ) Γ) (List.Subset.refl _) d)
      exact ⟨.eqRefl t ha,
             .eqRefl t (derivable_weak (list_swap_subset ψ (BoundedFormula.equal t t) Γ) (List.Subset.refl _) hb)⟩
    | eqReplEqL t s u C heq hctx d =>
      rcases List.mem_cons.mp heq with hEq1 | heq'
      · cases hEq1
      · rcases List.mem_cons.mp hctx with hEq2 | hctx'
        · cases hEq2
        · have ⟨ha, hb⟩ :=
            ih (derivable_weak (list_swap_subset (BoundedFormula.equal (substHole C s) u) (φ.imp ψ) Γ) (List.Subset.refl _) d)
          exact ⟨.eqReplEqL t s u C heq' hctx' ha,
                 .eqReplEqL t s u C (List.mem_cons_of_mem _ heq') (List.mem_cons_of_mem _ hctx')
                   (derivable_weak (list_swap_subset ψ (BoundedFormula.equal (substHole C s) u) Γ) (List.Subset.refl _) hb)⟩
    | eqReplEqR t s u C heq hctx d =>
      rcases List.mem_cons.mp heq with hEq1 | heq'
      · cases hEq1
      · rcases List.mem_cons.mp hctx with hEq2 | hctx'
        · cases hEq2
        · have ⟨ha, hb⟩ :=
            ih (derivable_weak (list_swap_subset (BoundedFormula.equal u (substHole C s)) (φ.imp ψ) Γ) (List.Subset.refl _) d)
          exact ⟨.eqReplEqR t s u C heq' hctx' ha,
                 .eqReplEqR t s u C (List.mem_cons_of_mem _ heq') (List.mem_cons_of_mem _ hctx')
                   (derivable_weak (list_swap_subset ψ (BoundedFormula.equal u (substHole C s)) Γ) (List.Subset.refl _) hb)⟩
    | eqReplRel R t s Cs heq hctx d =>
      rcases List.mem_cons.mp heq with hEq1 | heq'
      · cases hEq1
      · rcases List.mem_cons.mp hctx with hEq2 | hctx'
        · cases hEq2
        · have ⟨ha, hb⟩ :=
            ih (derivable_weak (list_swap_subset (BoundedFormula.rel R (fun i => substHole (Cs i) s)) (φ.imp ψ) Γ) (List.Subset.refl _) d)
          exact ⟨.eqReplRel R t s Cs heq' hctx' ha,
                 .eqReplRel R t s Cs (List.mem_cons_of_mem _ heq') (List.mem_cons_of_mem _ hctx')
                   (derivable_weak (list_swap_subset ψ (BoundedFormula.rel R (fun i => substHole (Cs i) s)) Γ) (List.Subset.refl _) hb)⟩

/-- Height-preserving right-implication inversion (`impR_inv`) in `G3c=`. -/
theorem impR_inv [Infinite α] {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
    (d : Derivable h Γ (BoundedFormula.imp φ ψ :: Δ)) :
    Derivable h (φ :: Γ) (ψ :: Δ) := by
  induction h generalizing Γ Δ with
  | zero =>
    cases d with
    | ax_rel R ts hL hR =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · exact .ax_rel R ts (List.mem_cons_of_mem _ hL) (List.mem_cons_of_mem _ hR')
    | ax_eq t₁ t₂ hL hR =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · exact .ax_eq t₁ t₂ (List.mem_cons_of_mem _ hL) (List.mem_cons_of_mem _ hR')
    | botL hL =>
      exact .botL (List.mem_cons_of_mem _ hL)
  | succ h ih =>
    cases d with
    | ax_rel R ts hL hR =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · exact .ax_rel R ts (List.mem_cons_of_mem _ hL) (List.mem_cons_of_mem _ hR')
    | ax_eq t₁ t₂ hL hR =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · exact .ax_eq t₁ t₂ (List.mem_cons_of_mem _ hL) (List.mem_cons_of_mem _ hR')
    | botL hL =>
      exact .botL (List.mem_cons_of_mem _ hL)
    | @impL _ _ _ χ₁ χ₂ hL d₁ d₂ =>
      have h1 := ih (derivable_weak (List.Subset.refl _) (list_swap_subset χ₁ (φ.imp ψ) Δ) d₁)
      have h2 := ih d₂
      exact .impL (List.mem_cons_of_mem _ hL)
        (derivable_weak (List.Subset.refl _) (list_swap_subset ψ χ₁ Δ) h1)
        (derivable_weak (list_swap_subset φ χ₂ Γ) (List.Subset.refl _) h2)
    | @impR _ _ _ χ₁ χ₂ hR d =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
        have h1 := ih (derivable_weak (List.Subset.refl _) (list_swap_subset ψ (φ.imp ψ) Δ) d)
        have h1' := derivable_weak (list_dup_subset φ Γ) (list_dup_subset ψ Δ) h1
        exact derivable_mono_height (Nat.le_succ h) h1'
      · have h1 := ih (derivable_weak (List.Subset.refl _) (list_swap_subset χ₂ (φ.imp ψ) Δ) d)
        exact .impR (List.mem_cons_of_mem _ hR')
          (derivable_weak (list_swap_subset φ χ₁ Γ) (list_swap_subset ψ χ₂ Δ) h1)
    | @allL _ _ _ χ t hL d =>
      exact .allL t (List.mem_cons_of_mem _ hL)
        (derivable_weak (list_swap_subset φ (instTerm χ t) Γ) (List.Subset.refl _) (ih d))
    | @allR _ _ _ χ y hR hfresh d =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · have h1 := ih (derivable_weak (List.Subset.refl _) (list_swap_subset (instTerm χ (Term.var y)) (φ.imp ψ) Δ) d)
        have hfresh' : y ∉ freeVarSetList (φ :: Γ) ∪ freeVarSetList (ψ :: Δ) := by
          simp only [Set.mem_union, freeVarSetList_cons] at hfresh ⊢
          rintro ((h1 | h2) | (h3 | h4))
          · exact hfresh (Or.inr (Or.inl (Or.inl h1)))
          · exact hfresh (Or.inl h2)
          · exact hfresh (Or.inr (Or.inl (Or.inr h3)))
          · exact hfresh (Or.inr (Or.inr h4))
        exact .allR y (List.mem_cons_of_mem _ hR') hfresh'
          (derivable_weak (List.Subset.refl _) (list_swap_subset ψ (instTerm χ (Term.var y)) Δ) h1)
    | eqRefl t d =>
      exact .eqRefl t (derivable_weak (list_swap_subset φ (BoundedFormula.equal t t) Γ) (List.Subset.refl _) (ih d))
    | eqReplEqL t s u C heq hctx d =>
      exact .eqReplEqL t s u C (List.mem_cons_of_mem _ heq) (List.mem_cons_of_mem _ hctx)
        (derivable_weak (list_swap_subset φ (BoundedFormula.equal (substHole C s) u) Γ) (List.Subset.refl _) (ih d))
    | eqReplEqR t s u C heq hctx d =>
      exact .eqReplEqR t s u C (List.mem_cons_of_mem _ heq) (List.mem_cons_of_mem _ hctx)
        (derivable_weak (list_swap_subset φ (BoundedFormula.equal u (substHole C s)) Γ) (List.Subset.refl _) (ih d))
    | eqReplRel R t s Cs heq hctx d =>
      exact .eqReplRel R t s Cs (List.mem_cons_of_mem _ heq) (List.mem_cons_of_mem _ hctx)
        (derivable_weak (list_swap_subset φ (BoundedFormula.rel R (fun i => substHole (Cs i) s)) Γ) (List.Subset.refl _) (ih d))

/-- Height-preserving right-universal inversion (`allR_inv`) in `G3c=`, valid for an arbitrary
instantiation term `t : L.Term α`. -/
theorem allR_inv [Infinite α] {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1}
    (t : L.Term α) (d : Derivable h Γ (BoundedFormula.all φ :: Δ)) :
    Derivable h Γ (instTerm φ t :: Δ) := by
  induction h generalizing Γ Δ with
  | zero =>
    cases d with
    | ax_rel R ts hL hR =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · exact .ax_rel R ts hL (List.mem_cons_of_mem _ hR')
    | ax_eq t₁ t₂ hL hR =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · exact .ax_eq t₁ t₂ hL (List.mem_cons_of_mem _ hR')
    | botL hL => exact .botL hL
  | succ h ih =>
    cases d with
    | ax_rel R ts hL hR =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · exact .ax_rel R ts hL (List.mem_cons_of_mem _ hR')
    | ax_eq t₁ t₂ hL hR =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · exact .ax_eq t₁ t₂ hL (List.mem_cons_of_mem _ hR')
    | botL hL => exact .botL hL
    | @impL _ _ _ χ₁ χ₂ hL d₁ d₂ =>
      have h1 := ih (derivable_weak (List.Subset.refl _) (list_swap_subset χ₁ φ.all Δ) d₁)
      exact .impL hL (derivable_weak (List.Subset.refl _) (list_swap_subset (instTerm φ t) χ₁ Δ) h1) (ih d₂)
    | @impR _ _ _ χ₁ χ₂ hR d =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
      · have h1 := ih (derivable_weak (List.Subset.refl _) (list_swap_subset χ₂ φ.all Δ) d)
        exact .impR (List.mem_cons_of_mem _ hR')
          (derivable_weak (List.Subset.refl _) (list_swap_subset (instTerm φ t) χ₂ Δ) h1)
    | @allL _ _ _ χ s hL d =>
      exact .allL s hL (ih d)
    | @allR _ _ _ χ y hR hfresh d =>
      rcases List.mem_cons.mp hR with hEq | hR'
      · cases hEq
        have hfresh' : y ∉ freeVarSetList Γ ∪ freeVarSetList (φ.all :: Δ) ∪ freeVarSet φ := by
          rintro ((h1 | h2) | h3)
          · exact hfresh (Or.inl h1)
          · exact hfresh (Or.inr h2)
          · exact hfresh (Or.inr (mem_freeVarSetList.mpr ⟨φ.all, List.mem_cons_self, h3⟩))
        have hd_t := derivable_subst_fresh t hfresh' d
        have hd_inv := ih (derivable_weak (List.Subset.refl _) (list_swap_subset (instTerm φ t) φ.all Δ) hd_t)
        have hd_c := derivable_weak (List.Subset.refl _) (list_dup_subset (instTerm φ t) Δ) hd_inv
        exact derivable_mono_height (Nat.le_succ h) hd_c
      · obtain ⟨z, hz⟩ := exists_fresh_var_sequent Γ (instTerm φ t :: Δ)
        have hfresh' : y ∉ freeVarSetList Γ ∪ freeVarSetList (φ.all :: Δ) ∪ freeVarSet χ := by
          rintro ((h1 | h2) | h3)
          · exact hfresh (Or.inl h1)
          · exact hfresh (Or.inr h2)
          · exact hfresh (Or.inr (mem_freeVarSetList.mpr ⟨χ.all, List.mem_cons_of_mem _ hR', h3⟩))
        have hd_z := derivable_subst_fresh (Term.var z) hfresh' d
        have h1 := ih (derivable_weak (List.Subset.refl _) (list_swap_subset (instTerm χ (Term.var z)) φ.all Δ) hd_z)
        exact .allR z (List.mem_cons_of_mem _ hR') hz
          (derivable_weak (List.Subset.refl _) (list_swap_subset (instTerm φ t) (instTerm χ (Term.var z)) Δ) h1)
    | eqRefl s d =>
      exact .eqRefl s (ih d)
    | eqReplEqL s₁ s₂ u C heq hctx d =>
      exact .eqReplEqL s₁ s₂ u C heq hctx (ih d)
    | eqReplEqR s₁ s₂ u C heq hctx d =>
      exact .eqReplEqR s₁ s₂ u C heq hctx (ih d)
    | eqReplRel R s₁ s₂ Cs heq hctx d =>
      exact .eqReplRel R s₁ s₂ Cs heq hctx (ih d)

end StructuralAndInversion

section Soundness

variable {L : Language.{u, v}} {α : Type w}

/-- Semantic validity of a sequent `Γ ⇒ Δ` in universe `m`: in every nonempty `L`-structure
`M : Type m` and valuation `v : α → M`, if every formula in `Γ` holds, then some formula in `Δ`
holds. -/
def SemanticallyValid (Γ Δ : List (L.Formula α)) : Prop :=
  ∀ (M : Type m) [Nonempty M] [L.Structure M] (v : α → M),
    (∀ φ ∈ Γ, φ.Realize v) → ∃ ψ ∈ Δ, ψ.Realize v

/-- Soundness of `G3c=` with the cut rule with respect to Mathlib's `Formula.Realize`. -/
theorem soundness_withCut {Γ Δ : List (L.Formula α)} (d : ProvableWithCut Γ Δ) :
    SemanticallyValid.{u, v, w, m} Γ Δ := by
  induction d with
  | ax_rel R ts hL hR =>
    intro M _ _ v hΓ
    exact ⟨BoundedFormula.rel R ts, hR, hΓ _ hL⟩
  | ax_eq t₁ t₂ hL hR =>
    intro M _ _ v hΓ
    exact ⟨BoundedFormula.equal t₁ t₂, hR, hΓ _ hL⟩
  | botL hL =>
    intro M _ _ v hΓ
    exact False.elim (hΓ _ hL)
  | @impL Γ Δ φ ψ hL _ _ ih₁ ih₂ =>
    intro M _ _ v hΓ
    rcases ih₁ M v hΓ with ⟨χ, hχ, hχv⟩
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · have hψ : ψ.Realize v := (hΓ _ hL) hχv
      exact ih₂ M v fun θ hθ => by
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact hψ
        · exact hΓ θ hθ'
    · exact ⟨χ, hχ', hχv⟩
  | @impR Γ Δ φ ψ hR _ ih =>
    intro M _ _ v hΓ
    by_cases hφ : φ.Realize v
    · rcases ih M v (fun θ hθ => by
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact hφ
        · exact hΓ θ hθ') with ⟨χ, hχ, hχv⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨φ.imp χ, hR, fun _ => hχv⟩
      · exact ⟨χ, hχ', hχv⟩
    · exact ⟨φ.imp ψ, hR, fun h => False.elim (hφ h)⟩
  | @allL Γ Δ φ t hL _ ih =>
    intro M _ _ v hΓ
    have hall : ∀ x : M, φ.Realize v (Fin.snoc (α := fun _ => M) default x) := hΓ _ hL
    have hinst : (instTerm φ t).Realize v := (realize_instTerm φ t v).mpr (hall (t.realize v))
    exact ih M v fun θ hθ => by
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact hinst
      · exact hΓ θ hθ'
  | @allR Γ Δ φ y hR hfresh _ ih =>
    intro M _ _ v hΓ
    classical
    by_cases hall : Formula.Realize (φ.all) v
    · exact ⟨φ.all, hR, hall⟩
    · have hnot : ∃ a : M, ¬ φ.Realize v (Fin.snoc (α := fun _ => M) default a) := by
        simpa [Formula.Realize, BoundedFormula.Realize] using hall
      rcases hnot with ⟨a, ha⟩
      let v' : α → M := fun x => if x = y then a else v x
      have hΓ' : ∀ θ ∈ Γ, θ.Realize v' := by
        intro θ hθ
        have heq := realize_eq_of_eq_on_freeVarSet θ (v₁ := v') (v₂ := v) (xs := default) fun x hx => by
          have hxy : x ≠ y := by
            intro hxy; subst hxy
            exact hfresh (Or.inl (mem_freeVarSetList.mpr ⟨θ, hθ, hx⟩))
          simp [v', hxy]
        exact heq.mpr (hΓ θ hθ)
      rcases ih M v' hΓ' with ⟨χ, hχ, hχv'⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exfalso
        have h1 : φ.Realize v' (Fin.snoc (α := fun _ => M) default a) := by
          have h2 := (realize_instTerm φ (Term.var y) v').mp hχv'
          simpa [v', Term.realize] using h2
        have h3 := (realize_eq_of_eq_on_freeVarSet φ (v₁ := v') (v₂ := v)
          (xs := Fin.snoc (α := fun _ => M) default a) fun x hx => by
            have hxy : x ≠ y := by
              intro hxy; subst hxy
              exact hfresh (Or.inr (mem_freeVarSetList.mpr ⟨φ.all, hR, hx⟩))
            simp [v', hxy]).mp h1
        exact ha h3
      · refine ⟨χ, hχ', ?_⟩
        have heq := realize_eq_of_eq_on_freeVarSet χ (v₁ := v') (v₂ := v) (xs := default) fun x hx => by
          have hxy : x ≠ y := by
            intro hxy; subst hxy
            exact hfresh (Or.inr (mem_freeVarSetList.mpr ⟨χ, hχ', hx⟩))
          simp [v', hxy]
        exact heq.mp hχv'
  | eqRefl t _ ih =>
    intro M _ _ v hΓ
    exact ih M v fun θ hθ => by
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · rfl
      · exact hΓ θ hθ'
  | eqReplEqL t s u C heq hctx _ ih =>
    intro M _ _ v hΓ
    have hts : t.realize (Sum.elim v default) = s.realize (Sum.elim v default) := hΓ _ heq
    have hcu : (substHole C t).realize (Sum.elim v default) = u.realize (Sum.elim v default) := hΓ _ hctx
    have hcs : (substHole C s).realize (Sum.elim v default) = u.realize (Sum.elim v default) :=
      (realize_substHole C hts).symm.trans hcu
    exact ih M v fun θ hθ => by
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact hcs
      · exact hΓ θ hθ'
  | eqReplEqR t s u C heq hctx _ ih =>
    intro M _ _ v hΓ
    have hts : t.realize (Sum.elim v default) = s.realize (Sum.elim v default) := hΓ _ heq
    have huc : u.realize (Sum.elim v default) = (substHole C t).realize (Sum.elim v default) := hΓ _ hctx
    have hcs : u.realize (Sum.elim v default) = (substHole C s).realize (Sum.elim v default) :=
      huc.trans (realize_substHole C hts)
    exact ih M v fun θ hθ => by
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact hcs
      · exact hΓ θ hθ'
  | eqReplRel R t s Cs heq hctx _ ih =>
    intro M _ _ v hΓ
    have hts : t.realize (Sum.elim v default) = s.realize (Sum.elim v default) := hΓ _ heq
    have hrel : Structure.RelMap R (fun i => (substHole (Cs i) t).realize (Sum.elim v default)) :=
      hΓ _ hctx
    have hfun : (fun i => (substHole (Cs i) t).realize (Sum.elim v default)) =
        (fun i => (substHole (Cs i) s).realize (Sum.elim v default)) := by
      funext i
      exact realize_substHole (Cs i) hts
    rw [hfun] at hrel
    exact ih M v fun θ hθ => by
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact hrel
      · exact hΓ θ hθ'
  | cut φ _ _ ih₁ ih₂ =>
    intro M _ _ v hΓ
    rcases ih₁ M v hΓ with ⟨χ, hχ, hχv⟩
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact ih₂ M v fun θ hθ => by
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact hχv
        · exact hΓ θ hθ'
    · exact ⟨χ, hχ', hχv⟩

/-- Soundness of cut-free `G3c=`. -/
theorem soundness {Γ Δ : List (L.Formula α)} (h : Provable Γ Δ) :
    SemanticallyValid.{u, v, w, m} Γ Δ :=
  soundness_withCut h.toWithCut

end Soundness

end TruthMines.Core.Logic.GentzenCutElimination
