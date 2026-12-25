module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Find
public import TruthMines.Core.Complexity.CookLevin.CNF

/-!
# Resolution Proof System

Formalization of the propositional Resolution proof system (both DAG-like and tree-like, with
weakening) built directly on `TruthMines.Core.Complexity.CookLevin` literals, clauses, and CNF
formulas (`Lit`, `Clause`, `CNF`).

## Main definitions and results

- `negLit`: literal complement `⟨l.var, !l.pos⟩`.
- `ResClause`, `ResCNF`, `toResClause`, `toResCNF`: finite-set clause and CNF views bridging
  directly to `CookLevin.Clause` and `CookLevin.CNF` via `toResClause_satisfiedBy_iff` and
  `toResCNF_satisfiable_iff`.
- `ResDerivation`, `ResRefutation`: DAG-like Resolution derivations and refutations with size
  and width measures.
- `TreeResDerivation`: tree-like Resolution derivations with `leafCount`, `size`, `width`, and
  `toResRefutation`.
- `restrictCNF`, `ResRefutation.restrict`, `TreeResDerivation.restrict`, and
  `combine_restricted_refutations`: literal restriction and un-restriction combinators used for
  completeness and the Ben-Sasson–Wigderson size–width trade-offs.
- `ResRefutation.unsatisfiable`, `TreeResDerivation.unsatisfiable`: soundness of Resolution.
- `resolution_complete_tree`, `resolution_complete`, `cnf_unsatisfiable_iff_refutable`,
  `cnf_unsatisfiable_iff_tree_refutable`: refutational completeness of Resolution.
- `minResWidth` and `minResWidth_le_vars_card`: minimum Resolution refutation width.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.ProofComplexity

open TruthMines.Core.Complexity.CookLevin

/-! ### Literals, clauses, CNFs, and bridge to `CookLevin.CNF` -/

/-- Complement (negation) of a `CookLevin.Lit`. -/
def negLit (l : Lit) : Lit := ⟨l.var, !l.pos⟩

@[simp]
lemma negLit_var (l : Lit) : (negLit l).var = l.var := rfl

@[simp]
lemma negLit_pos (l : Lit) : (negLit l).pos = !l.pos := rfl

@[simp]
lemma negLit_negLit (l : Lit) : negLit (negLit l) = l := by
  cases l; simp [negLit]

lemma negLit_ne_self (l : Lit) : negLit l ≠ l := by
  cases l with
  | mk v p =>
      cases p <;> simp [negLit]

@[simp]
lemma eval_negLit (α : ℕ → Bool) (l : Lit) : (negLit l).eval α = !(l.eval α) := by
  cases l with
  | mk v p =>
      cases p <;> simp [negLit, Lit.eval]

/-- A Resolution clause is a finite set of `CookLevin.Lit` literals. -/
abbrev ResClause := Finset Lit

/-- A Resolution CNF formula is a finite set of Resolution clauses. -/
abbrev ResCNF := Finset ResClause

/-- Convert a `CookLevin.Clause` (list of literals) to a `ResClause`. -/
def toResClause (c : Clause) : ResClause := c.toFinset

/-- Convert a `CookLevin.CNF` (list of clauses) to a `ResCNF`. -/
def toResCNF (φ : CNF) : ResCNF := (φ.map toResClause).toFinset

/-- Width (number of distinct literals) of a Resolution clause. -/
def clauseWidth (C : ResClause) : ℕ := C.card

/-- Maximum clause width of a Resolution CNF. -/
def cnfWidth (F : ResCNF) : ℕ := F.sup clauseWidth

/-- Set of variable indices occurring in a Resolution clause. -/
def clauseVars (C : ResClause) : Finset ℕ := C.image Lit.var

/-- Set of variable indices occurring in a Resolution CNF. -/
def cnfVars (F : ResCNF) : Finset ℕ := F.biUnion clauseVars

/-- Truth assignment `α` satisfies clause `C` if some literal in `C` evaluates to `true`. -/
def ClauseSatisfiedBy (C : ResClause) (α : ℕ → Bool) : Prop :=
  ∃ l ∈ C, l.eval α = true

/-- Truth assignment `α` satisfies CNF `F` if it satisfies every clause in `F`. -/
def CNFSatisfiedBy (F : ResCNF) (α : ℕ → Bool) : Prop :=
  ∀ C ∈ F, ClauseSatisfiedBy C α

/-- A Resolution CNF is satisfiable if some truth assignment satisfies all its clauses. -/
def CNFSatisfiable (F : ResCNF) : Prop :=
  ∃ α : ℕ → Bool, CNFSatisfiedBy F α

lemma clauseWidth_le_of_subset {C₁ C₂ : ResClause} (h : C₁ ⊆ C₂) :
    clauseWidth C₁ ≤ clauseWidth C₂ :=
  Finset.card_le_card h

lemma clauseVars_card_le_width (C : ResClause) : (clauseVars C).card ≤ clauseWidth C :=
  Finset.card_image_le

lemma clauseWidth_le_of_mem {F : ResCNF} {C : ResClause} (h : C ∈ F) :
    clauseWidth C ≤ cnfWidth F :=
  Finset.le_sup (f := clauseWidth) h

lemma not_clauseSatisfiedBy_empty (α : ℕ → Bool) : ¬ ClauseSatisfiedBy ∅ α := by
  rintro ⟨l, hl, _⟩
  exact Finset.notMem_empty l hl

lemma clauseSatisfiedBy_mono {C₁ C₂ : ResClause} {α : ℕ → Bool}
    (hsub : C₁ ⊆ C₂) (h : ClauseSatisfiedBy C₁ α) : ClauseSatisfiedBy C₂ α := by
  rcases h with ⟨l, hl, hev⟩
  exact ⟨l, hsub hl, hev⟩

lemma clauseSatisfiedBy_congr {C : ResClause} {α β : ℕ → Bool}
    (h : ∀ v ∈ clauseVars C, α v = β v) : ClauseSatisfiedBy C α ↔ ClauseSatisfiedBy C β := by
  constructor
  · rintro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    have hv : α l.var = β l.var := h l.var (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
    cases l with | mk v p => cases p <;> simp_all [Lit.eval]
  · rintro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    have hv : α l.var = β l.var := h l.var (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
    cases l with | mk v p => cases p <;> simp_all [Lit.eval]

lemma cnfSatisfiedBy_congr {F : ResCNF} {α β : ℕ → Bool}
    (h : ∀ v ∈ cnfVars F, α v = β v) : CNFSatisfiedBy F α ↔ CNFSatisfiedBy F β := by
  constructor
  · intro hF C hC
    exact (clauseSatisfiedBy_congr (fun v hv => h v (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩))).mp
      (hF C hC)
  · intro hF C hC
    exact (clauseSatisfiedBy_congr (fun v hv => h v (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩))).mpr
      (hF C hC)

lemma toResClause_satisfiedBy_iff (α : ℕ → Bool) (c : Clause) :
    ClauseSatisfiedBy (toResClause c) α ↔ c.eval α = true := by
  simp [toResClause, ClauseSatisfiedBy, Clause.eval]

lemma toResCNF_satisfiedBy_iff (α : ℕ → Bool) (φ : CNF) :
    CNFSatisfiedBy (toResCNF φ) α ↔ φ.eval α = true := by
  simp only [toResCNF, CNFSatisfiedBy, CNF.eval, List.mem_toFinset, List.mem_map,
    List.all_eq_true]
  constructor
  · intro h c hc
    exact (toResClause_satisfiedBy_iff α c).mp (h (toResClause c) ⟨c, hc, rfl⟩)
  · rintro h C ⟨c, hc, rfl⟩
    exact (toResClause_satisfiedBy_iff α c).mpr (h c hc)

lemma toResCNF_satisfiable_iff (φ : CNF) :
    CNFSatisfiable (toResCNF φ) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, (toResCNF_satisfiedBy_iff α φ).mp hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, (toResCNF_satisfiedBy_iff α φ).mpr hα⟩

/-! ### Restriction by a literal -/

/-- Restrict a CNF formula `F` by setting literal `ℓ` to `true`:
clauses containing `ℓ` are satisfied and removed; `negLit ℓ` is removed from remaining clauses. -/
def restrictCNF (ℓ : Lit) (F : ResCNF) : ResCNF :=
  (F.filter (fun C => ℓ ∉ C)).image (fun C => C.erase (negLit ℓ))

lemma mem_restrictCNF {ℓ : Lit} {F : ResCNF} {C' : ResClause} :
    C' ∈ restrictCNF ℓ F ↔ ∃ C ∈ F, ℓ ∉ C ∧ C.erase (negLit ℓ) = C' := by
  simp [restrictCNF, and_assoc]

lemma restrictCNF_width_le (ℓ : Lit) (F : ResCNF) :
    cnfWidth (restrictCNF ℓ F) ≤ cnfWidth F := by
  unfold cnfWidth
  refine Finset.sup_le fun C' hC' => ?_
  rcases mem_restrictCNF.mp hC' with ⟨C, hC, _, rfl⟩
  exact le_trans (clauseWidth_le_of_subset (Finset.erase_subset _ _))
    (clauseWidth_le_of_mem hC)

lemma restrictCNF_notMem_lit (ℓ : Lit) (F : ResCNF) {C' : ResClause} (hC' : C' ∈ restrictCNF ℓ F) :
    ℓ ∉ C' ∧ negLit ℓ ∉ C' := by
  rcases mem_restrictCNF.mp hC' with ⟨C, _, hnot, rfl⟩
  exact ⟨fun h => hnot (Finset.mem_of_mem_erase h), Finset.notMem_erase _ _⟩

lemma restrictCNF_vars_subset (ℓ : Lit) (F : ResCNF) :
    cnfVars (restrictCNF ℓ F) ⊆ (cnfVars F).erase ℓ.var := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨C', hC', hvC'⟩
  rcases mem_restrictCNF.mp hC' with ⟨C, hC, hnot, rfl⟩
  rcases Finset.mem_image.mp hvC' with ⟨l, hl, rfl⟩
  have hlC : l ∈ C := Finset.mem_of_mem_erase hl
  have hne_neg : l ≠ negLit ℓ := Finset.ne_of_mem_erase hl
  have hne_lit : l ≠ ℓ := fun h => hnot (h ▸ hlC)
  have hv_ne : l.var ≠ ℓ.var := by
    intro heq
    cases l with | mk lv lp =>
    cases ℓ with | mk ℓv ℓp =>
    dsimp only at heq; subst heq
    cases lp <;> cases ℓp
    · exact hne_lit rfl
    · exact hne_neg rfl
    · exact hne_neg rfl
    · exact hne_lit rfl
  exact Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_image.mpr ⟨l, hlC, rfl⟩⟩⟩

lemma restrictCNF_of_notMem_vars {ℓ : Lit} {F : ResCNF} (h : ℓ.var ∉ cnfVars F) :
    restrictCNF ℓ F = F := by
  ext C
  rw [mem_restrictCNF]
  constructor
  · rintro ⟨A, hA, _, rfl⟩
    have hneg : negLit ℓ ∉ A := fun hmem =>
      h (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_image.mpr ⟨negLit ℓ, hmem, rfl⟩⟩)
    rw [Finset.erase_eq_of_notMem hneg]
    exact hA
  · intro hC
    have hnot : ℓ ∉ C := fun hmem =>
      h (Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_image.mpr ⟨ℓ, hmem, rfl⟩⟩)
    have hneg : negLit ℓ ∉ C := fun hmem =>
      h (Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_image.mpr ⟨negLit ℓ, hmem, rfl⟩⟩)
    exact ⟨C, hC, hnot, Finset.erase_eq_of_notMem hneg⟩

lemma restrictCNF_idem (ℓ : Lit) (F : ResCNF) :
    restrictCNF ℓ (restrictCNF ℓ F) = restrictCNF ℓ F := by
  refine restrictCNF_of_notMem_vars ?_
  intro hmem
  have := restrictCNF_vars_subset ℓ F hmem
  exact (Finset.notMem_erase _ _) this

lemma restrictCNF_unsatisfiable {ℓ : Lit} {F : ResCNF} (hunsat : ¬ CNFSatisfiable F) :
    ¬ CNFSatisfiable (restrictCNF ℓ F) := by
  rintro ⟨α, hα⟩
  apply hunsat
  let β : ℕ → Bool := Function.update α ℓ.var ℓ.pos
  refine ⟨β, fun C hC => ?_⟩
  by_cases hℓ : ℓ ∈ C
  · refine ⟨ℓ, hℓ, ?_⟩
    cases ℓ with | mk v p => cases p <;> simp [Lit.eval, β]
  · have hC' : C.erase (negLit ℓ) ∈ restrictCNF ℓ F := mem_restrictCNF.mpr ⟨C, hC, hℓ, rfl⟩
    rcases hα _ hC' with ⟨l, hl, hev⟩
    have hlC : l ∈ C := Finset.mem_of_mem_erase hl
    have hne_neg : l ≠ negLit ℓ := Finset.ne_of_mem_erase hl
    have hne_lit : l ≠ ℓ := fun h => hℓ (h ▸ hlC)
    have hv_ne : l.var ≠ ℓ.var := by
      intro heq
      cases l with | mk lv lp =>
      cases ℓ with | mk ℓv ℓp =>
      dsimp only at heq; subst heq
      cases lp <;> cases ℓp <;> simp_all [negLit]
    refine ⟨l, hlC, ?_⟩
    have hβ : β l.var = α l.var := Function.update_of_ne hv_ne _ _
    cases l with | mk v p => cases p <;> simp_all [Lit.eval]

/-! ### Resolution inference rule, DAG-like proofs, and Tree-like proofs -/

/-- Soundness of a single Resolution step on variable `v`. -/
lemma resolve_sound {C₁ C₂ : ResClause} {α : ℕ → Bool} (v : ℕ)
    (h₁ : ClauseSatisfiedBy C₁ α) (h₂ : ClauseSatisfiedBy C₂ α) :
    ClauseSatisfiedBy ((C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩)) α := by
  cases hv : α v with
  | false =>
      rcases h₁ with ⟨l, hl, hev⟩
      have hne : l ≠ ⟨v, true⟩ := by
        intro heq; subst heq; simp [Lit.eval, hv] at hev
      exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl⟩), hev⟩
  | true =>
      rcases h₂ with ⟨l, hl, hev⟩
      have hne : l ≠ ⟨v, false⟩ := by
        intro heq; subst heq; simp [Lit.eval, hv] at hev
      exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl⟩), hev⟩

/-- A valid step at line `i` of a DAG-like Resolution derivation from `F` (axiom, weakening,
or binary resolution). -/
def ResStep (F : ResCNF) {m : ℕ} (clause : Fin m → ResClause) (i : Fin m) : Prop :=
  clause i ∈ F ∨
  (∃ j : Fin m, j < i ∧ clause j ⊆ clause i) ∨
  (∃ j k : Fin m, j < i ∧ k < i ∧ ∃ v : ℕ,
    ⟨v, true⟩ ∈ clause j ∧ ⟨v, false⟩ ∈ clause k ∧
    clause i = (clause j).erase ⟨v, true⟩ ∪ (clause k).erase ⟨v, false⟩)

/-- A DAG-like Resolution derivation from `F`. -/
structure ResDerivation (F : ResCNF) where
  size : ℕ
  clause : Fin size → ResClause
  valid : ∀ i : Fin size, ResStep F clause i

/-- A DAG-like Resolution refutation of `F` is a derivation containing the empty clause `∅`. -/
structure ResRefutation (F : ResCNF) extends ResDerivation F where
  hasEmpty : ∃ i : Fin size, clause i = ∅

/-- Maximum clause width occurring in a DAG-like Resolution derivation. -/
def ResDerivation.width {F : ResCNF} (π : ResDerivation F) : ℕ :=
  Finset.univ.sup (fun i : Fin π.size => clauseWidth (π.clause i))

/-- Set of variables occurring in a DAG-like Resolution derivation. -/
def ResDerivation.vars {F : ResCNF} (π : ResDerivation F) : Finset ℕ :=
  Finset.univ.biUnion (fun i : Fin π.size => clauseVars (π.clause i))

lemma ResDerivation.clause_width_le {F : ResCNF} (π : ResDerivation F) (i : Fin π.size) :
    clauseWidth (π.clause i) ≤ π.width :=
  Finset.le_sup (f := fun j : Fin π.size => clauseWidth (π.clause j)) (Finset.mem_univ i)

lemma ResRefutation.size_pos {F : ResCNF} (π : ResRefutation F) : 0 < π.size := by
  rcases π.hasEmpty with ⟨i, _⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

/-- Soundness of DAG-like Resolution derivations. -/
theorem ResDerivation.sound {F : ResCNF} (π : ResDerivation F) {α : ℕ → Bool}
    (hF : CNFSatisfiedBy F α) : ∀ i : Fin π.size, ClauseSatisfiedBy (π.clause i) α := by
  have hmain : ∀ (m : ℕ) (hm : m < π.size), ClauseSatisfiedBy (π.clause ⟨m, hm⟩) α := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm
        rcases π.valid ⟨m, hm⟩ with hax | ⟨j, hji, hsub⟩ | ⟨j, k, hji, hki, v, _, _, hres⟩
        · exact hF _ hax
        · exact clauseSatisfiedBy_mono hsub (ih j.val hji j.isLt)
        · rw [hres]
          exact resolve_sound v (ih j.val hji j.isLt) (ih k.val hki k.isLt)
  intro i
  exact hmain i.val i.isLt

/-- Soundness of DAG-like Resolution refutations. -/
theorem ResRefutation.unsatisfiable {F : ResCNF} (π : ResRefutation F) : ¬ CNFSatisfiable F := by
  rintro ⟨α, hα⟩
  rcases π.hasEmpty with ⟨i, hi⟩
  have h := π.sound hα i
  rw [hi] at h
  exact not_clauseSatisfiedBy_empty α h

/-! ### Tree-like Resolution derivations -/

/-- A tree-like Resolution derivation of clause `C` from `F`. -/
inductive TreeResDerivation (F : ResCNF) : ResClause → Type
  | ax {C : ResClause} (h : C ∈ F) : TreeResDerivation F C
  | weaken {C₁ C₂ : ResClause} (h : C₁ ⊆ C₂) (d : TreeResDerivation F C₁) :
      TreeResDerivation F C₂
  | resolve {C₁ C₂ : ResClause} (v : ℕ)
      (h₁ : ⟨v, true⟩ ∈ C₁) (h₂ : ⟨v, false⟩ ∈ C₂)
      (d₁ : TreeResDerivation F C₁) (d₂ : TreeResDerivation F C₂) :
      TreeResDerivation F ((C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩))

/-- Number of axiom leaves in a tree-like Resolution derivation. -/
def TreeResDerivation.leafCount {F : ResCNF} : {C : ResClause} → TreeResDerivation F C → ℕ
  | _, .ax _ => 1
  | _, .weaken _ d => d.leafCount
  | _, .resolve _ _ _ d₁ d₂ => d₁.leafCount + d₂.leafCount

/-- Total number of nodes in a tree-like Resolution derivation. -/
def TreeResDerivation.size {F : ResCNF} : {C : ResClause} → TreeResDerivation F C → ℕ
  | _, .ax _ => 1
  | _, .weaken _ d => d.size + 1
  | _, .resolve _ _ _ d₁ d₂ => d₁.size + d₂.size + 1

/-- Maximum clause width in a tree-like Resolution derivation. -/
def TreeResDerivation.width {F : ResCNF} : {C : ResClause} → TreeResDerivation F C → ℕ
  | C, .ax _ => clauseWidth C
  | C, .weaken _ d => max (clauseWidth C) d.width
  | _, .resolve (C₁ := C₁) (C₂ := C₂) v _ _ d₁ d₂ =>
      max (clauseWidth ((C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩))) (max d₁.width d₂.width)

lemma TreeResDerivation.leafCount_cast {F : ResCNF} {C₁ C₂ : ResClause} (h : C₁ = C₂)
    (d : TreeResDerivation F C₁) :
    (h ▸ d : TreeResDerivation F C₂).leafCount = d.leafCount := by
  subst h; rfl

lemma TreeResDerivation.width_cast {F : ResCNF} {C₁ C₂ : ResClause} (h : C₁ = C₂)
    (d : TreeResDerivation F C₁) :
    (h ▸ d : TreeResDerivation F C₂).width = d.width := by
  subst h; rfl

lemma TreeResDerivation.leafCount_pos {F : ResCNF} {C : ResClause} (d : TreeResDerivation F C) :
    1 ≤ d.leafCount := by
  induction d with
  | ax _ => exact le_rfl
  | weaken _ _ ih => exact ih
  | resolve _ _ _ _ _ ih₁ ih₂ => simp [leafCount]; omega

lemma TreeResDerivation.leafCount_le_size {F : ResCNF} {C : ResClause} (d : TreeResDerivation F C) :
    d.leafCount ≤ d.size := by
  induction d with
  | ax _ => exact le_rfl
  | weaken _ _ ih => simp [leafCount, size]; omega
  | resolve _ _ _ _ _ ih₁ ih₂ => simp [leafCount, size]; omega

lemma TreeResDerivation.clause_width_le {F : ResCNF} {C : ResClause} (d : TreeResDerivation F C) :
    clauseWidth C ≤ d.width := by
  cases d with
  | ax _ => exact le_rfl
  | weaken _ _ => exact le_max_left _ _
  | resolve _ _ _ _ _ => exact le_max_left _ _

/-- Soundness of tree-like Resolution derivations. -/
theorem TreeResDerivation.sound {F : ResCNF} {C : ResClause} (d : TreeResDerivation F C)
    {α : ℕ → Bool} (hF : CNFSatisfiedBy F α) : ClauseSatisfiedBy C α := by
  induction d with
  | ax h => exact hF _ h
  | weaken h _ ih => exact clauseSatisfiedBy_mono h ih
  | resolve v _ _ _ _ ih₁ ih₂ => exact resolve_sound v ih₁ ih₂

/-- Soundness of tree-like Resolution refutations. -/
theorem TreeResDerivation.unsatisfiable {F : ResCNF} (d : TreeResDerivation F ∅) :
    ¬ CNFSatisfiable F := by
  rintro ⟨α, hα⟩
  exact not_clauseSatisfiedBy_empty α (d.sound hα)

/-! ### Building and composing DAG-like derivations -/

/-- Empty DAG-like derivation. -/
def ResDerivation.empty (F : ResCNF) : ResDerivation F where
  size := 0
  clause := Fin.elim0
  valid := fun i => i.elim0

/-- Append one valid line `C` to a DAG-like derivation `π`. -/
def ResDerivation.snoc {F : ResCNF} (π : ResDerivation F) (C : ResClause)
    (hC : C ∈ F ∨
      (∃ j : Fin π.size, π.clause j ⊆ C) ∨
      (∃ j k : Fin π.size, ∃ v : ℕ,
        ⟨v, true⟩ ∈ π.clause j ∧ ⟨v, false⟩ ∈ π.clause k ∧
        C = (π.clause j).erase ⟨v, true⟩ ∪ (π.clause k).erase ⟨v, false⟩)) :
    ResDerivation F where
  size := π.size + 1
  clause := Fin.snoc π.clause C
  valid := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [ResStep, Fin.snoc_last]
      rcases hC with hax | ⟨j, hsub⟩ | ⟨j, k, v, h₁, h₂, hres⟩
      · exact Or.inl hax
      · exact Or.inr (Or.inl ⟨j.castSucc, Fin.castSucc_lt_last j, by simpa using hsub⟩)
      · exact Or.inr (Or.inr ⟨j.castSucc, k.castSucc, Fin.castSucc_lt_last j,
          Fin.castSucc_lt_last k, v, by simpa using h₁, by simpa using h₂, by simpa using hres⟩)
    · intro j
      simp only [ResStep, Fin.snoc_castSucc]
      rcases π.valid j with hax | ⟨j', hlt, hsub⟩ | ⟨j', k', hlt1, hlt2, v, h₁, h₂, hres⟩
      · exact Or.inl hax
      · exact Or.inr (Or.inl ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hlt, by simpa using hsub⟩)
      · exact Or.inr (Or.inr ⟨j'.castSucc, k'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hlt1,
          Fin.castSucc_lt_castSucc_iff.mpr hlt2, v, by simpa using h₁, by simpa using h₂,
          by simpa using hres⟩)

lemma ResDerivation.snoc_width {F : ResCNF} (π : ResDerivation F) (C : ResClause) (hC) :
    (π.snoc C hC).width = max π.width (clauseWidth C) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    refine Fin.lastCases ?_ ?_ i
    · simp [snoc]
    · intro j
      simp only [snoc, Fin.snoc_castSucc]
      exact le_trans (π.clause_width_le j) (le_max_left _ _)
  · refine max_le ?_ ?_
    · refine Finset.sup_le fun j _ => ?_
      have := (π.snoc C hC).clause_width_le j.castSucc
      simpa [snoc] using this
    · have := (π.snoc C hC).clause_width_le (Fin.last π.size)
      simpa [snoc] using this

/-- Concatenate two DAG-like derivations from the same CNF `F`. -/
def ResDerivation.append {F : ResCNF} (π₁ π₂ : ResDerivation F) : ResDerivation F where
  size := π₁.size + π₂.size
  clause := Fin.append π₁.clause π₂.clause
  valid := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i₁
      simp only [ResStep, Fin.append_left]
      rcases π₁.valid i₁ with hax | ⟨j, hlt, hsub⟩ | ⟨j, k, hlt1, hlt2, v, h₁, h₂, hres⟩
      · exact Or.inl hax
      · exact Or.inr (Or.inl ⟨Fin.castAdd π₂.size j, hlt, by simpa using hsub⟩)
      · exact Or.inr (Or.inr ⟨Fin.castAdd π₂.size j, Fin.castAdd π₂.size k,
          hlt1, hlt2, v, by simpa using h₁, by simpa using h₂, by simpa using hres⟩)
    · intro i₂
      simp only [ResStep, Fin.append_right]
      rcases π₂.valid i₂ with hax | ⟨j, hlt, hsub⟩ | ⟨j, k, hlt1, hlt2, v, h₁, h₂, hres⟩
      · exact Or.inl hax
      · exact Or.inr (Or.inl ⟨Fin.natAdd π₁.size j,
          Nat.add_lt_add_left hlt π₁.size, by simpa using hsub⟩)
      · exact Or.inr (Or.inr ⟨Fin.natAdd π₁.size j, Fin.natAdd π₁.size k,
          Nat.add_lt_add_left hlt1 π₁.size, Nat.add_lt_add_left hlt2 π₁.size,
          v, by simpa using h₁, by simpa using h₂, by simpa using hres⟩)

lemma ResDerivation.append_width {F : ResCNF} (π₁ π₂ : ResDerivation F) :
    (π₁.append π₂).width = max π₁.width π₂.width := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    refine Fin.addCases ?_ ?_ i
    · intro i₁
      simpa [append] using le_trans (π₁.clause_width_le i₁) (le_max_left _ _)
    · intro i₂
      simpa [append] using le_trans (π₂.clause_width_le i₂) (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine Finset.sup_le fun i₁ _ => ?_
      have := (π₁.append π₂).clause_width_le (Fin.castAdd π₂.size i₁)
      simpa [append] using this
    · refine Finset.sup_le fun i₂ _ => ?_
      have := (π₁.append π₂).clause_width_le (Fin.natAdd π₁.size i₂)
      simpa [append] using this

/-- Convert a tree-like Resolution derivation into a DAG-like derivation ending in `C`. -/
def TreeResDerivation.toResDerivation {F : ResCNF} :
    {C : ResClause} → (d : TreeResDerivation F C) →
      Σ' (π : ResDerivation F) (i : Fin π.size),
        π.size = d.size ∧ π.width ≤ d.width ∧ π.clause i = C
  | C, .ax h =>
      let π := (ResDerivation.empty F).snoc C (Or.inl h)
      ⟨π, Fin.last 0, rfl,
        by
          rw [show π.width = max (ResDerivation.empty F).width (clauseWidth C) from
            ResDerivation.snoc_width ..]
          simp [ResDerivation.empty, ResDerivation.width, TreeResDerivation.width],
        by exact Fin.snoc_last (α := fun _ => ResClause) C (ResDerivation.empty F).clause⟩
  | C, .weaken hsub d =>
      let ⟨π₁, i₁, hsize₁, hwidth₁, hi₁⟩ := d.toResDerivation
      let π := π₁.snoc C (Or.inr (Or.inl ⟨i₁, hi₁.symm ▸ hsub⟩))
      ⟨π, Fin.last π₁.size, by simp [π, ResDerivation.snoc, size, hsize₁],
        by
          rw [show π.width = max π₁.width (clauseWidth C) from ResDerivation.snoc_width ..]
          simp only [width]
          exact max_le (le_trans hwidth₁ (le_max_right _ _)) (le_max_left _ _),
        by exact Fin.snoc_last (α := fun _ => ResClause) C π₁.clause⟩
  | _, .resolve (C₁ := C₁) (C₂ := C₂) v h₁ h₂ d₁ d₂ =>
      let ⟨π₁, i₁, hsize₁, hwidth₁, hi₁⟩ := d₁.toResDerivation
      let ⟨π₂, i₂, hsize₂, hwidth₂, hi₂⟩ := d₂.toResDerivation
      let π₁₂ := π₁.append π₂
      let j₁ : Fin π₁₂.size := Fin.castAdd π₂.size i₁
      let j₂ : Fin π₁₂.size := Fin.natAdd π₁.size i₂
      have hj₁ : π₁₂.clause j₁ = C₁ := by simp [π₁₂, ResDerivation.append, j₁, hi₁]
      have hj₂ : π₁₂.clause j₂ = C₂ := by simp [π₁₂, ResDerivation.append, j₂, hi₂]
      let C : ResClause := C₁.erase ⟨v, true⟩ ∪ C₂.erase ⟨v, false⟩
      let π := π₁₂.snoc C (Or.inr (Or.inr ⟨j₁, j₂, v, hj₁.symm ▸ h₁, hj₂.symm ▸ h₂,
        by rw [hj₁, hj₂]⟩))
      ⟨π, Fin.last π₁₂.size, by simp [π, π₁₂, ResDerivation.snoc, ResDerivation.append, size, hsize₁, hsize₂],
        by
          rw [show π.width = max π₁₂.width (clauseWidth C) from ResDerivation.snoc_width ..,
            ResDerivation.append_width]
          simp only [width]
          exact max_le
            (max_le (le_trans hwidth₁ (le_trans (le_max_left _ _) (le_max_right _ _)))
                    (le_trans hwidth₂ (le_trans (le_max_right _ _) (le_max_right _ _))))
            (le_max_left _ _),
        by simp [π, ResDerivation.snoc, C]⟩

/-- Convert a tree-like Resolution refutation into a DAG-like Resolution refutation of the
same size and at most the same width. -/
def TreeResDerivation.toResRefutation {F : ResCNF} (d : TreeResDerivation F ∅) :
    ResRefutation F :=
  let ⟨π, i, _, _, hi⟩ := d.toResDerivation
  { π with hasEmpty := ⟨i, hi⟩ }

/-- Transport a `ResRefutation` along an equality of CNFs. -/
def ResRefutation.castCNF {F₁ F₂ : ResCNF} (h : F₁ = F₂) (π : ResRefutation F₁) :
    ResRefutation F₂ := h ▸ π

lemma ResRefutation.castCNF_size {F₁ F₂ : ResCNF} (h : F₁ = F₂) (π : ResRefutation F₁) :
    (π.castCNF h).size = π.size := by subst h; rfl

lemma ResRefutation.castCNF_width {F₁ F₂ : ResCNF} (h : F₁ = F₂) (π : ResRefutation F₁) :
    (π.castCNF h).width = π.width := by subst h; rfl

lemma ResRefutation.castCNF_vars {F₁ F₂ : ResCNF} (h : F₁ = F₂) (π : ResRefutation F₁) :
    (π.castCNF h).vars = π.vars := by subst h; rfl

lemma ResRefutation.castCNF_notMem {F₁ F₂ : ResCNF} (h : F₁ = F₂) (π : ResRefutation F₁) (l : Lit)
    (hnot : ∀ i : Fin π.size, l ∉ π.clause i) :
    ∀ i : Fin (π.castCNF h).size, l ∉ (π.castCNF h).clause i := by
  subst h; exact hnot

/-! ### Restricting DAG-like and Tree-like Resolution proofs -/

lemma erase_union_comm {C₁ C₂ : ResClause} {a b c : Lit} :
    ((C₁.erase a) ∪ (C₂.erase b)).erase c =
      ((C₁.erase c).erase a) ∪ ((C₂.erase c).erase b) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_union]
  tauto

/-- Restrict a DAG-like Resolution derivation by setting literal `ℓ` to `true`:
lines containing `ℓ` are dropped, and `negLit ℓ` is erased from surviving lines. -/
def ResDerivation.restrict {F : ResCNF} (π : ResDerivation F) (ℓ : Lit) :
    ResDerivation (restrictCNF ℓ F) :=
  let S : Finset (Fin π.size) := Finset.univ.filter (fun i => ℓ ∉ π.clause i)
  let emb : Fin S.card ↪o Fin π.size := S.orderEmbOfFin rfl
  { size := S.card
    clause := fun idx => (π.clause (emb idx)).erase (negLit ℓ)
    valid := by
      intro idx
      have hnot : ℓ ∉ π.clause (emb idx) := by
        have hmem : emb idx ∈ S := S.orderEmbOfFin_mem rfl idx
        exact (Finset.mem_filter.mp hmem).2
      have findIdx : ∀ j : Fin π.size, ℓ ∉ π.clause j → j < emb idx →
          ∃ idx' : Fin S.card, idx' < idx ∧ emb idx' = j := by
        intro j hj hlt
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hrange : j ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact hjS
        rcases hrange with ⟨idx', hidx'⟩
        refine ⟨idx', ?_, hidx'⟩
        rw [← emb.lt_iff_lt, hidx']
        exact hlt
      rcases π.valid (emb idx) with hax | ⟨j, hji, hsub⟩ | ⟨j, k, hji, hki, v, h₁, h₂, hres⟩
      · exact Or.inl (mem_restrictCNF.mpr ⟨π.clause (emb idx), hax, hnot, rfl⟩)
      · have hjnot : ℓ ∉ π.clause j := fun h => hnot (hsub h)
        rcases findIdx j hjnot hji with ⟨idx', hlt, heq⟩
        refine Or.inr (Or.inl ⟨idx', hlt, ?_⟩)
        dsimp only
        rw [heq]
        exact Finset.erase_subset_erase _ hsub
      · by_cases hv : ℓ.var = v
        · cases hℓ : ℓ with | mk lv lp =>
          subst hℓ
          dsimp only at hv
          subst hv
          cases lp with
          | true =>
              have hknot : ⟨lv, true⟩ ∉ π.clause k := by
                intro hmem
                have : ⟨lv, true⟩ ∈ π.clause (emb idx) := by
                  rw [hres]
                  exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(by intro h; cases h), hmem⟩)
                exact hnot this
              rcases findIdx k hknot hki with ⟨idx', hlt, heq⟩
              refine Or.inr (Or.inl ⟨idx', hlt, ?_⟩)
              dsimp only
              rw [heq, hres]
              intro x hx
              have hxne : x ≠ ⟨lv, false⟩ := Finset.ne_of_mem_erase hx
              have hxk : x ∈ π.clause k := Finset.mem_of_mem_erase hx
              exact Finset.mem_erase.mpr ⟨hxne,
                Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxne, hxk⟩)⟩
          | false =>
              have hjnot : ⟨lv, false⟩ ∉ π.clause j := by
                intro hmem
                have : ⟨lv, false⟩ ∈ π.clause (emb idx) := by
                  rw [hres]
                  exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(by intro h; cases h), hmem⟩)
                exact hnot this
              rcases findIdx j hjnot hji with ⟨idx', hlt, heq⟩
              refine Or.inr (Or.inl ⟨idx', hlt, ?_⟩)
              dsimp only
              rw [heq, hres]
              intro x hx
              have hxne : x ≠ ⟨lv, true⟩ := Finset.ne_of_mem_erase hx
              have hxj : x ∈ π.clause j := Finset.mem_of_mem_erase hx
              exact Finset.mem_erase.mpr ⟨hxne,
                Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne, hxj⟩)⟩
        · have hne1 : ℓ ≠ ⟨v, true⟩ := fun h => hv (congrArg Lit.var h)
          have hne2 : ℓ ≠ ⟨v, false⟩ := fun h => hv (congrArg Lit.var h)
          have hne3 : (⟨v, true⟩ : Lit) ≠ negLit ℓ := fun h => hv (congrArg Lit.var h).symm
          have hne4 : (⟨v, false⟩ : Lit) ≠ negLit ℓ := fun h => hv (congrArg Lit.var h).symm
          have hjnot : ℓ ∉ π.clause j := fun hmem =>
            hnot (hres ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, hmem⟩))
          have hknot : ℓ ∉ π.clause k := fun hmem =>
            hnot (hres ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hmem⟩))
          rcases findIdx j hjnot hji with ⟨idx₁, hlt₁, heq₁⟩
          rcases findIdx k hknot hki with ⟨idx₂, hlt₂, heq₂⟩
          refine Or.inr (Or.inr ⟨idx₁, idx₂, hlt₁, hlt₂, v, ?_, ?_, ?_⟩)
          · dsimp only; rw [heq₁]; exact Finset.mem_erase.mpr ⟨hne3, h₁⟩
          · dsimp only; rw [heq₂]; exact Finset.mem_erase.mpr ⟨hne4, h₂⟩
          · dsimp only; rw [heq₁, heq₂, hres, erase_union_comm] }

lemma ResDerivation.restrict_size_le {F : ResCNF} (π : ResDerivation F) (ℓ : Lit) :
    (π.restrict ℓ).size ≤ π.size := by
  simpa [ResDerivation.restrict] using
    (Finset.card_le_univ (Finset.univ.filter (fun i : Fin π.size => ℓ ∉ π.clause i)))

lemma ResDerivation.restrict_width_le {F : ResCNF} (π : ResDerivation F) (ℓ : Lit) :
    (π.restrict ℓ).width ≤ π.width := by
  refine Finset.sup_le fun idx _ => ?_
  exact le_trans (clauseWidth_le_of_subset (Finset.erase_subset _ _))
    (π.clause_width_le _)

lemma ResDerivation.restrict_notMem_lit {F : ResCNF} (π : ResDerivation F) (ℓ : Lit)
    (idx : Fin (π.restrict ℓ).size) :
    ℓ ∉ (π.restrict ℓ).clause idx ∧ negLit ℓ ∉ (π.restrict ℓ).clause idx := by
  dsimp only [ResDerivation.restrict]
  have hmem := (Finset.univ.filter (fun i : Fin π.size => ℓ ∉ π.clause i)).orderEmbOfFin_mem rfl idx
  have hnot := (Finset.mem_filter.mp hmem).2
  exact ⟨fun h => hnot (Finset.mem_of_mem_erase h), Finset.notMem_erase _ _⟩

lemma ResDerivation.restrict_vars_subset {F : ResCNF} (π : ResDerivation F) (ℓ : Lit) :
    (π.restrict ℓ).vars ⊆ π.vars.erase ℓ.var := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨idx, _, hvidx⟩
  rcases Finset.mem_image.mp hvidx with ⟨l, hl, rfl⟩
  have ⟨hnot1, hnot2⟩ := π.restrict_notMem_lit ℓ idx
  have hne1 : l ≠ ℓ := fun h => hnot1 (h ▸ hl)
  have hne2 : l ≠ negLit ℓ := fun h => hnot2 (h ▸ hl)
  have hvne : l.var ≠ ℓ.var := by
    intro heq
    cases l with | mk lv lp =>
    cases ℓ with | mk ℓv ℓp =>
    dsimp only at heq; subst heq
    cases lp <;> cases ℓp <;> simp_all [negLit]
  refine Finset.mem_erase.mpr ⟨hvne, ?_⟩
  dsimp only [ResDerivation.restrict] at hl
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨l, Finset.mem_of_mem_erase hl, rfl⟩⟩

/-- Restrict a DAG-like Resolution refutation by setting literal `ℓ` to `true`. -/
def ResRefutation.restrict {F : ResCNF} (π : ResRefutation F) (ℓ : Lit) :
    ResRefutation (restrictCNF ℓ F) where
  toResDerivation := π.toResDerivation.restrict ℓ
  hasEmpty := by
    rcases π.hasEmpty with ⟨i, hi⟩
    let S := Finset.univ.filter (fun j : Fin π.size => ℓ ∉ π.clause j)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; exact Finset.notMem_empty ℓ⟩
    have hrange : i ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hiS
    rcases hrange with ⟨idx, hidx⟩
    exact ⟨idx, by simp [ResDerivation.restrict, S, hidx, hi]⟩

/-- Wide-clause counting lemma for restriction (key step of Ben-Sasson–Wigderson). -/
lemma ResRefutation.restrict_wide_card_le {F : ResCNF} (π : ResRefutation F) (ℓ : Lit) (d : ℕ) :
    (Finset.univ.filter (fun idx : Fin (π.restrict ℓ).size =>
        d ≤ clauseWidth ((π.restrict ℓ).clause idx))).card ≤
      (Finset.univ.filter (fun i : Fin π.size =>
        d ≤ clauseWidth (π.clause i) ∧ ℓ ∉ π.clause i)).card := by
  let S := Finset.univ.filter (fun j : Fin π.size => ℓ ∉ π.clause j)
  let emb : Fin S.card ↪o Fin π.size := S.orderEmbOfFin rfl
  refine Finset.card_le_card_of_injOn (fun idx => emb idx) ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    have hmem : emb idx ∈ S := S.orderEmbOfFin_mem rfl idx
    have hnot : ℓ ∉ π.clause (emb idx) := (Finset.mem_filter.mp hmem).2
    have hw : clauseWidth ((π.restrict ℓ).clause idx) ≤ clauseWidth (π.clause (emb idx)) :=
      clauseWidth_le_of_subset (Finset.erase_subset _ _)
    exact ⟨le_trans hidx hw, hnot⟩
  · intro a _ b _ hab
    exact emb.injective hab

/-- Restrict a tree-like Resolution derivation of `C` (with `ℓ ∉ C`) by setting `ℓ` to `true`,
producing a tree-like derivation of `C.erase (negLit ℓ)` from `restrictCNF ℓ F` with no larger
leaf count. -/
def TreeResDerivation.restrict {F : ResCNF} (ℓ : Lit) :
    {C : ResClause} → (d : TreeResDerivation F C) → ℓ ∉ C →
      { d' : TreeResDerivation (restrictCNF ℓ F) (C.erase (negLit ℓ)) //
        d'.leafCount ≤ d.leafCount }
  | C, .ax h, hnot =>
      ⟨.ax (mem_restrictCNF.mpr ⟨C, h, hnot, rfl⟩), le_rfl⟩
  | _, .weaken hsub d, hnot =>
      let ⟨d', hle⟩ := d.restrict ℓ (fun h => hnot (hsub h))
      ⟨.weaken (Finset.erase_subset_erase _ hsub) d', hle⟩
  | _, .resolve (C₁ := C₁) (C₂ := C₂) v h₁ h₂ d₁ d₂, hnot =>
      if hv : ℓ.var = v then
        if hp : ℓ.pos = true then
          have hℓeq : ℓ = ⟨v, true⟩ := by cases ℓ; simp_all
          have hnegeq : negLit ℓ = ⟨v, false⟩ := by rw [hℓeq]; rfl
          have hknot : ℓ ∉ C₂ := by
            intro hmem
            apply hnot
            rw [hℓeq] at hmem ⊢
            exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(fun h => by cases h), hmem⟩)
          let ⟨d₂', hle₂⟩ := d₂.restrict ℓ hknot
          have hsub : C₂.erase (negLit ℓ) ⊆ (C₁.erase ⟨v, true⟩ ∪ C₂.erase ⟨v, false⟩).erase (negLit ℓ) := by
            intro x hx
            have hxne : x ≠ negLit ℓ := Finset.ne_of_mem_erase hx
            have hxk : x ∈ C₂ := Finset.mem_of_mem_erase hx
            have hxne' : x ≠ ⟨v, false⟩ := hnegeq ▸ hxne
            exact Finset.mem_erase.mpr ⟨hxne,
              Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxne', hxk⟩)⟩
          ⟨.weaken hsub d₂', le_trans hle₂ (Nat.le_add_left _ _)⟩
        else
          have hpf : ℓ.pos = false := Bool.eq_false_iff.mpr hp
          have hℓeq : ℓ = ⟨v, false⟩ := by cases ℓ; simp_all
          have hnegeq : negLit ℓ = ⟨v, true⟩ := by rw [hℓeq]; rfl
          have hjnot : ℓ ∉ C₁ := by
            intro hmem
            apply hnot
            rw [hℓeq] at hmem ⊢
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(fun h => by cases h), hmem⟩)
          let ⟨d₁', hle₁⟩ := d₁.restrict ℓ hjnot
          have hsub : C₁.erase (negLit ℓ) ⊆ (C₁.erase ⟨v, true⟩ ∪ C₂.erase ⟨v, false⟩).erase (negLit ℓ) := by
            intro x hx
            have hxne : x ≠ negLit ℓ := Finset.ne_of_mem_erase hx
            have hxj : x ∈ C₁ := Finset.mem_of_mem_erase hx
            have hxne' : x ≠ ⟨v, true⟩ := hnegeq ▸ hxne
            exact Finset.mem_erase.mpr ⟨hxne,
              Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne', hxj⟩)⟩
          ⟨.weaken hsub d₁', le_trans hle₁ (Nat.le_add_right _ _)⟩
      else
        have hne1 : ℓ ≠ ⟨v, true⟩ := fun h => hv (congrArg Lit.var h)
        have hne2 : ℓ ≠ ⟨v, false⟩ := fun h => hv (congrArg Lit.var h)
        have hne3 : (⟨v, true⟩ : Lit) ≠ negLit ℓ := fun h => hv (congrArg Lit.var h).symm
        have hne4 : (⟨v, false⟩ : Lit) ≠ negLit ℓ := fun h => hv (congrArg Lit.var h).symm
        have hjnot : ℓ ∉ C₁ := fun h =>
          hnot (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, h⟩))
        have hknot : ℓ ∉ C₂ := fun h =>
          hnot (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, h⟩))
        let ⟨d₁', hle₁⟩ := d₁.restrict ℓ hjnot
        let ⟨d₂', hle₂⟩ := d₂.restrict ℓ hknot
        let dr := TreeResDerivation.resolve v
          (Finset.mem_erase.mpr ⟨hne3, h₁⟩)
          (Finset.mem_erase.mpr ⟨hne4, h₂⟩) d₁' d₂'
        ⟨erase_union_comm.symm ▸ dr, by
          rw [TreeResDerivation.leafCount_cast]
          exact Nat.add_le_add hle₁ hle₂⟩

/-! ### Un-restricting and combining restricted refutations -/

private lemma insert_erase_union {C₁ C₂ : ResClause} {a b x : Lit}
    (ha : x ≠ a) (hb : x ≠ b) :
    (insert x C₁).erase a ∪ (insert x C₂).erase b =
      insert x (C₁.erase a ∪ C₂.erase b) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro (⟨h1, rfl | h2⟩ | ⟨h1, rfl | h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨ha, Or.inl rfl⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩

/-- Lift a refutation of `restrictCNF ℓ F` to a derivation from `F` of the unit clause `{negLit ℓ}`,
increasing width by at most `1` (above `cnfWidth F`). -/
theorem unrestrict_to_unit {F : ResCNF} (ℓ : Lit) (π : ResRefutation (restrictCNF ℓ F)) :
    ∃ (d : ResDerivation F) (i : Fin d.size),
      d.clause i = {negLit ℓ} ∧ d.width ≤ max (cnfWidth F) (π.width + 1) := by
  classical
  let π' : ResRefutation (restrictCNF ℓ F) :=
    (π.restrict ℓ).castCNF (restrictCNF_idem ℓ F)
  have hπ'_width : π'.width ≤ π.width := by
    rw [ResRefutation.castCNF_width]
    exact π.toResDerivation.restrict_width_le ℓ
  have hπ'_notMem : ∀ idx : Fin π'.size, ℓ ∉ π'.clause idx ∧ negLit ℓ ∉ π'.clause idx := by
    intro idx
    exact ⟨ResRefutation.castCNF_notMem (restrictCNF_idem ℓ F) (π.restrict ℓ) ℓ
        (fun i => (π.toResDerivation.restrict_notMem_lit ℓ i).1) idx,
      ResRefutation.castCNF_notMem (restrictCNF_idem ℓ F) (π.restrict ℓ) (negLit ℓ)
        (fun i => (π.toResDerivation.restrict_notMem_lit ℓ i).2) idx⟩
  have hbuild : ∀ (k : ℕ) (hk : k ≤ π'.size),
      ∃ (d : ResDerivation F) (mapIdx : ∀ i : Fin π'.size, i.val < k → Fin d.size),
        d.width ≤ max (cnfWidth F) (π'.width + 1) ∧
        ∀ i (hi : i.val < k), d.clause (mapIdx i hi) = insert (negLit ℓ) (π'.clause i) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨ResDerivation.empty F, fun _ hi => absurd hi (Nat.not_lt_zero _), ?_,
          fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
        simp [ResDerivation.empty, ResDerivation.width]
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨d, mapIdx, hdw, hmap⟩
        let cur : Fin π'.size := ⟨k, hk⟩
        have hcur_w : clauseWidth (insert (negLit ℓ) (π'.clause cur)) ≤ π'.width + 1 := by
          unfold clauseWidth
          exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (π'.clause_width_le cur) 1)
        rcases π'.valid cur with hax | ⟨j, hji, hsub⟩ | ⟨j, j₂, hji, hj₂i, v, h₁, h₂, hres⟩
        · rcases mem_restrictCNF.mp hax with ⟨A, hAF, _, hAeq⟩
          let d1 := d.snoc A (Or.inl hAF)
          have hsubA : A ⊆ insert (negLit ℓ) (π'.clause cur) := by
            intro x hx
            by_cases hxneg : x = negLit ℓ
            · exact hxneg ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hAeq ▸ Finset.mem_erase.mpr ⟨hxneg, hx⟩)
          let d2 := d1.snoc (insert (negLit ℓ) (π'.clause cur))
            (Or.inr (Or.inl ⟨Fin.last d.size, by simpa [d1, ResDerivation.snoc] using hsubA⟩))
          refine ⟨d2, fun i hi =>
            if hlt : i.val < k then ((mapIdx i hlt).castSucc).castSucc
            else Fin.last d1.size, ?_, ?_⟩
          · rw [show d2.width = max d1.width _ from ResDerivation.snoc_width ..,
              show d1.width = max d.width (clauseWidth A) from ResDerivation.snoc_width ..]
            exact max_le
              (max_le hdw (le_trans (clauseWidth_le_of_mem hAF) (le_max_left _ _)))
              (le_trans hcur_w (le_max_right _ _))
          · intro i hi
            by_cases hlt : i.val < k
            · simp only [hlt, ↓reduceDIte, d2, d1, ResDerivation.snoc, Fin.snoc_castSucc]
              exact hmap i hlt
            · have hik : i = cur := Fin.ext (by dsimp [cur]; omega)
              subst hik
              simp only [hlt, ↓reduceDIte, d2, ResDerivation.snoc, Fin.snoc_last]
        · have hjlt : j.val < k := hji
          let d1 := d.snoc (insert (negLit ℓ) (π'.clause cur))
            (Or.inr (Or.inl ⟨mapIdx j hjlt,
              by rw [hmap j hjlt]; exact Finset.insert_subset_insert _ hsub⟩))
          refine ⟨d1, fun i hi =>
            if hlt : i.val < k then (mapIdx i hlt).castSucc else Fin.last d.size, ?_, ?_⟩
          · rw [show d1.width = max d.width _ from ResDerivation.snoc_width ..]
            exact max_le hdw (le_trans hcur_w (le_max_right _ _))
          · intro i hi
            by_cases hlt : i.val < k
            · simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_castSucc]
              exact hmap i hlt
            · have hik : i = cur := Fin.ext (by dsimp [cur]; omega)
              subst hik
              simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_last]
        · have hjlt : j.val < k := hji
          have hj₂lt : j₂.val < k := hj₂i
          have hne_a : negLit ℓ ≠ ⟨v, true⟩ := fun h => (hπ'_notMem j).2 (h ▸ h₁)
          have hne_b : negLit ℓ ≠ ⟨v, false⟩ := fun h => (hπ'_notMem j₂).2 (h ▸ h₂)
          have hres' : insert (negLit ℓ) (π'.clause cur) =
              (d.clause (mapIdx j hjlt)).erase ⟨v, true⟩ ∪
                (d.clause (mapIdx j₂ hj₂lt)).erase ⟨v, false⟩ := by
            rw [hmap j hjlt, hmap j₂ hj₂lt, insert_erase_union hne_a hne_b, hres]
          let d1 := d.snoc (insert (negLit ℓ) (π'.clause cur))
            (Or.inr (Or.inr ⟨mapIdx j hjlt, mapIdx j₂ hj₂lt, v,
              by rw [hmap j hjlt]; exact Finset.mem_insert_of_mem h₁,
              by rw [hmap j₂ hj₂lt]; exact Finset.mem_insert_of_mem h₂,
              hres'⟩))
          refine ⟨d1, fun i hi =>
            if hlt : i.val < k then (mapIdx i hlt).castSucc else Fin.last d.size, ?_, ?_⟩
          · rw [show d1.width = max d.width _ from ResDerivation.snoc_width ..]
            exact max_le hdw (le_trans hcur_w (le_max_right _ _))
          · intro i hi
            by_cases hlt : i.val < k
            · simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_castSucc]
              exact hmap i hlt
            · have hik : i = cur := Fin.ext (by dsimp [cur]; omega)
              subst hik
              simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_last]
  rcases hbuild π'.size le_rfl with ⟨d, mapIdx, hdw, hmap⟩
  rcases π'.hasEmpty with ⟨ie, hie⟩
  refine ⟨d, mapIdx ie ie.isLt, ?_,
    le_trans hdw (max_le_max_left _ (Nat.add_le_add_right hπ'_width 1))⟩
  rw [hmap ie ie.isLt, hie]
  rfl

/-- Combine a refutation of `restrictCNF ℓ F` (width `w₁`) and a refutation of
`restrictCNF (negLit ℓ) F` (width `w₂`) into a refutation of `F` of width at most
`max (cnfWidth F) (max (w₁ + 1) w₂)`. -/
theorem combine_restricted_refutations {F : ResCNF} (ℓ : Lit)
    (π₁ : ResRefutation (restrictCNF ℓ F))
    (π₂ : ResRefutation (restrictCNF (negLit ℓ) F)) :
    ∃ π : ResRefutation F, π.width ≤ max (cnfWidth F) (max (π₁.width + 1) π₂.width) := by
  classical
  rcases unrestrict_to_unit ℓ π₁ with ⟨d₀, i_unit, hi_unit, hd₀w⟩
  let W := max (cnfWidth F) (max (π₁.width + 1) π₂.width)
  have hd₀W : d₀.width ≤ W :=
    le_trans hd₀w (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hbuild : ∀ (k : ℕ) (hk : k ≤ π₂.size),
      ∃ (d : ResDerivation F) (iu : Fin d.size)
        (mapIdx : ∀ i : Fin π₂.size, i.val < k → Fin d.size),
        d.clause iu = {negLit ℓ} ∧
        d.width ≤ W ∧
        ∀ i (hi : i.val < k), d.clause (mapIdx i hi) = π₂.clause i := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨d₀, i_unit, fun _ hi => absurd hi (Nat.not_lt_zero _), hi_unit, hd₀W,
          fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨d, iu, mapIdx, hiu, hdw, hmap⟩
        let cur : Fin π₂.size := ⟨k, hk⟩
        have hcurW : clauseWidth (π₂.clause cur) ≤ W :=
          le_trans (π₂.clause_width_le cur) (le_trans (le_max_right _ _) (le_max_right _ _))
        rcases π₂.valid cur with hax | ⟨j, hji, hsub⟩ | ⟨j, j₂, hji, hj₂i, v, h₁, h₂, hres⟩
        · rcases mem_restrictCNF.mp hax with ⟨A, hAF, _, hAeq⟩
          rw [negLit_negLit] at hAeq
          by_cases hℓA : ℓ ∈ A
          · let d1 := d.snoc A (Or.inl hAF)
            have hA_last : d1.clause (Fin.last d.size) = A := by simp [d1, ResDerivation.snoc]
            have hiu' : d1.clause iu.castSucc = {negLit ℓ} := by
              simp [d1, ResDerivation.snoc, hiu]
            have hres_step : ∃ j₁ j₂ : Fin d1.size, ∃ v : ℕ,
                ⟨v, true⟩ ∈ d1.clause j₁ ∧ ⟨v, false⟩ ∈ d1.clause j₂ ∧
                π₂.clause cur = (d1.clause j₁).erase ⟨v, true⟩ ∪ (d1.clause j₂).erase ⟨v, false⟩ := by
              cases hp : ℓ.pos with
              | true =>
                  have hℓeq : ℓ = ⟨ℓ.var, true⟩ := by cases ℓ; simp_all
                  refine ⟨Fin.last d.size, iu.castSucc, ℓ.var, ?_, ?_, ?_⟩
                  · rw [hA_last, ← hℓeq]; exact hℓA
                  · rw [hiu']; simp [negLit, hp]
                  · rw [hA_last, hiu', ← hAeq, ← hℓeq]
                    simp [negLit, hp]
              | false =>
                  have hℓeq : ℓ = ⟨ℓ.var, false⟩ := by cases ℓ; simp_all
                  refine ⟨iu.castSucc, Fin.last d.size, ℓ.var, ?_, ?_, ?_⟩
                  · rw [hiu']; simp [negLit, hp]
                  · rw [hA_last, ← hℓeq]; exact hℓA
                  · rw [hA_last, hiu', ← hAeq, ← hℓeq]
                    simp [negLit, hp]
            let d2 := d1.snoc (π₂.clause cur) (Or.inr (Or.inr hres_step))
            refine ⟨d2, (iu.castSucc).castSucc, fun i hi =>
              if hlt : i.val < k then ((mapIdx i hlt).castSucc).castSucc
              else Fin.last d1.size, ?_, ?_, ?_⟩
            · simp [d2, d1, ResDerivation.snoc, hiu]
            · rw [show d2.width = max d1.width _ from ResDerivation.snoc_width ..,
                show d1.width = max d.width (clauseWidth A) from ResDerivation.snoc_width ..]
              exact max_le
                (max_le hdw (le_trans (clauseWidth_le_of_mem hAF) (le_max_left _ _))) hcurW
            · intro i hi
              by_cases hlt : i.val < k
              · simp only [hlt, ↓reduceDIte, d2, d1, ResDerivation.snoc, Fin.snoc_castSucc]
                exact hmap i hlt
              · have hik : i = cur := Fin.ext (by dsimp [cur]; omega)
                subst hik
                simp only [hlt, ↓reduceDIte, d2, ResDerivation.snoc, Fin.snoc_last]
          · have hcur_eq_A : π₂.clause cur = A := by
              rw [← hAeq, Finset.erase_eq_of_notMem hℓA]
            let d1 := d.snoc (π₂.clause cur) (Or.inl (hcur_eq_A ▸ hAF))
            refine ⟨d1, iu.castSucc, fun i hi =>
              if hlt : i.val < k then (mapIdx i hlt).castSucc else Fin.last d.size, ?_, ?_, ?_⟩
            · simp [d1, ResDerivation.snoc, hiu]
            · rw [show d1.width = max d.width _ from ResDerivation.snoc_width ..]
              exact max_le hdw hcurW
            · intro i hi
              by_cases hlt : i.val < k
              · simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_castSucc]
                exact hmap i hlt
              · have hik : i = cur := Fin.ext (by dsimp [cur]; omega)
                subst hik
                simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_last]
        · have hjlt : j.val < k := hji
          let d1 := d.snoc (π₂.clause cur)
            (Or.inr (Or.inl ⟨mapIdx j hjlt, by rw [hmap j hjlt]; exact hsub⟩))
          refine ⟨d1, iu.castSucc, fun i hi =>
            if hlt : i.val < k then (mapIdx i hlt).castSucc else Fin.last d.size, ?_, ?_, ?_⟩
          · simp [d1, ResDerivation.snoc, hiu]
          · rw [show d1.width = max d.width _ from ResDerivation.snoc_width ..]
            exact max_le hdw hcurW
          · intro i hi
            by_cases hlt : i.val < k
            · simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_castSucc]
              exact hmap i hlt
            · have hik : i = cur := Fin.ext (by dsimp [cur]; omega)
              subst hik
              simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_last]
        · have hjlt : j.val < k := hji
          have hj₂lt : j₂.val < k := hj₂i
          let d1 := d.snoc (π₂.clause cur)
            (Or.inr (Or.inr ⟨mapIdx j hjlt, mapIdx j₂ hj₂lt, v,
              by rw [hmap j hjlt]; exact h₁,
              by rw [hmap j₂ hj₂lt]; exact h₂,
              by rw [hmap j hjlt, hmap j₂ hj₂lt]; exact hres⟩))
          refine ⟨d1, iu.castSucc, fun i hi =>
            if hlt : i.val < k then (mapIdx i hlt).castSucc else Fin.last d.size, ?_, ?_, ?_⟩
          · simp [d1, ResDerivation.snoc, hiu]
          · rw [show d1.width = max d.width _ from ResDerivation.snoc_width ..]
            exact max_le hdw hcurW
          · intro i hi
            by_cases hlt : i.val < k
            · simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_castSucc]
              exact hmap i hlt
            · have hik : i = cur := Fin.ext (by dsimp [cur]; omega)
              subst hik
              simp only [hlt, ↓reduceDIte, d1, ResDerivation.snoc, Fin.snoc_last]
  rcases hbuild π₂.size le_rfl with ⟨d, _, mapIdx, _, hdw, hmap⟩
  rcases π₂.hasEmpty with ⟨ie, hie⟩
  exact ⟨{ d with hasEmpty := ⟨mapIdx ie ie.isLt, by rw [hmap ie ie.isLt, hie]⟩ }, hdw⟩

/-! ### Refutational completeness of Resolution -/

/-- Refutational completeness of tree-like Resolution (with width bounded by `(cnfVars F).card`). -/
theorem resolution_complete_tree_with_width (F : ResCNF) (hunsat : ¬ CNFSatisfiable F) :
    ∃ d : TreeResDerivation F ∅, d.width ≤ (cnfVars F).card := by
  classical
  have hmain : ∀ (n : ℕ) (F : ResCNF), (cnfVars F).card ≤ n → ¬ CNFSatisfiable F →
      ∃ d : TreeResDerivation F ∅, d.width ≤ n := by
    intro n
    induction n with
    | zero =>
        intro F hcard hunsat
        have hvars : cnfVars F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        have hmem : (∅ : ResClause) ∈ F := by
          by_contra hnot
          apply hunsat
          refine ⟨fun _ => false, fun C hC => ?_⟩
          have hCempty : C = ∅ := by
            by_contra hne
            rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨l, hl⟩
            have : l.var ∈ cnfVars F :=
              Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩
            rw [hvars] at this
            exact Finset.notMem_empty _ this
          exact absurd (hCempty ▸ hC) hnot
        exact ⟨.ax hmem, by simp [TreeResDerivation.width, clauseWidth]⟩
    | succ n ih =>
        intro F hcard hunsat
        by_cases hemp : cnfVars F = ∅
        · have h0 : (cnfVars F).card ≤ n := by rw [hemp]; simp
          rcases ih F h0 hunsat with ⟨d, hdw⟩
          exact ⟨d, le_trans hdw (Nat.le_succ n)⟩
        · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨v, hv⟩
          have hcard0 : (cnfVars (restrictCNF ⟨v, false⟩ F)).card ≤ n := by
            have hsub := restrictCNF_vars_subset ⟨v, false⟩ F
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hv] at h1
            omega
          have hcard1 : (cnfVars (restrictCNF ⟨v, true⟩ F)).card ≤ n := by
            have hsub := restrictCNF_vars_subset ⟨v, true⟩ F
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hv] at h1
            omega
          rcases ih (restrictCNF ⟨v, false⟩ F) hcard0 (restrictCNF_unsatisfiable hunsat) with
            ⟨d₀, hd₀w⟩
          rcases ih (restrictCNF ⟨v, true⟩ F) hcard1 (restrictCNF_unsatisfiable hunsat) with
            ⟨d₁, hd₁w⟩
          have hlift : ∀ (ℓ : Lit) {C : ResClause} (d : TreeResDerivation (restrictCNF ℓ F) C),
              d.width ≤ n →
              ∃ C' : ResClause, C' ⊆ insert (negLit ℓ) C ∧
                ∃ d' : TreeResDerivation F C', d'.width ≤ n + 1 := by
            intro ℓ C d
            induction d with
            | ax h =>
                intro hdw
                rcases mem_restrictCNF.mp h with ⟨A, hAF, _, hAeq⟩
                have hAsub : A ⊆ insert (negLit ℓ) (A.erase (negLit ℓ)) := by
                  intro x hx
                  by_cases hxneg : x = negLit ℓ
                  · exact hxneg ▸ Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxneg, hx⟩)
                have hAw : clauseWidth A ≤ n + 1 := by
                  have hw1 : clauseWidth (A.erase (negLit ℓ)) ≤ n := by
                    simpa [hAeq, TreeResDerivation.width] using hdw
                  unfold clauseWidth at hw1 ⊢
                  have := Finset.card_le_card hAsub
                  exact le_trans this (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hw1 1))
                exact ⟨A, hAeq ▸ hAsub, .ax hAF, by simpa [TreeResDerivation.width] using hAw⟩
            | @weaken C₁ C₂ hsub d ihd =>
                intro hdw
                simp only [TreeResDerivation.width] at hdw
                have hwC₂ : clauseWidth C₂ ≤ n := le_trans (le_max_left _ _) hdw
                have hwd : d.width ≤ n := le_trans (le_max_right _ _) hdw
                rcases ihd hwd with ⟨C₁', hsub₁, d₁', hd₁'w⟩
                refine ⟨insert (negLit ℓ) C₂, Finset.Subset.rfl,
                  .weaken (le_trans hsub₁ (Finset.insert_subset_insert _ hsub)) d₁', ?_⟩
                simp only [TreeResDerivation.width]
                refine max_le ?_ hd₁'w
                unfold clauseWidth at hwC₂ ⊢
                exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hwC₂ 1)
            | @resolve C₁ C₂ u hu₁ hu₂ d₁ d₂ ih₁ ih₂ =>
                intro hdw
                simp only [TreeResDerivation.width] at hdw
                have hwC : clauseWidth ((C₁.erase ⟨u, true⟩) ∪ (C₂.erase ⟨u, false⟩)) ≤ n :=
                  le_trans (le_max_left _ _) hdw
                have hwd₁ : d₁.width ≤ n :=
                  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hdw)
                have hwd₂ : d₂.width ≤ n :=
                  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdw)
                rcases ih₁ hwd₁ with ⟨C₁', hsub₁, d₁', hd₁'w⟩
                rcases ih₂ hwd₂ with ⟨C₂', hsub₂, d₂', hd₂'w⟩
                by_cases h1 : ⟨u, true⟩ ∈ C₁'
                · by_cases h2 : ⟨u, false⟩ ∈ C₂'
                  · have hres_sub : C₁'.erase ⟨u, true⟩ ∪ C₂'.erase ⟨u, false⟩ ⊆
                        insert (negLit ℓ) (C₁.erase ⟨u, true⟩ ∪ C₂.erase ⟨u, false⟩) := by
                      intro x hx
                      rcases Finset.mem_union.mp hx with hx1 | hx2
                      · have hne := Finset.ne_of_mem_erase hx1
                        rcases Finset.mem_insert.mp (hsub₁ (Finset.mem_of_mem_erase hx1)) with rfl | hxm
                        · exact Finset.mem_insert_self _ _
                        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hxm⟩))
                      · have hne := Finset.ne_of_mem_erase hx2
                        rcases Finset.mem_insert.mp (hsub₂ (Finset.mem_of_mem_erase hx2)) with rfl | hxm
                        · exact Finset.mem_insert_self _ _
                        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hxm⟩))
                    refine ⟨C₁'.erase ⟨u, true⟩ ∪ C₂'.erase ⟨u, false⟩, hres_sub,
                      .resolve u h1 h2 d₁' d₂', ?_⟩
                    simp only [TreeResDerivation.width]
                    refine max_le ?_ (max_le hd₁'w hd₂'w)
                    exact le_trans (clauseWidth_le_of_subset hres_sub)
                      (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hwC 1))
                  · have hsubC₂' : C₂' ⊆ insert (negLit ℓ) (C₁.erase ⟨u, true⟩ ∪ C₂.erase ⟨u, false⟩) := by
                      intro x hx
                      have hne : x ≠ ⟨u, false⟩ := fun h => h2 (h ▸ hx)
                      rcases Finset.mem_insert.mp (hsub₂ hx) with rfl | hxm
                      · exact Finset.mem_insert_self _ _
                      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hxm⟩))
                    exact ⟨C₂', hsubC₂', d₂', hd₂'w⟩
                · have hsubC₁' : C₁' ⊆ insert (negLit ℓ) (C₁.erase ⟨u, true⟩ ∪ C₂.erase ⟨u, false⟩) := by
                    intro x hx
                    have hne : x ≠ ⟨u, true⟩ := fun h => h1 (h ▸ hx)
                    rcases Finset.mem_insert.mp (hsub₁ hx) with rfl | hxm
                    · exact Finset.mem_insert_self _ _
                    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hxm⟩))
                  exact ⟨C₁', hsubC₁', d₁', hd₁'w⟩
          rcases hlift ⟨v, false⟩ d₀ hd₀w with ⟨C₀', hsub₀, d₀', hd₀'w⟩
          rcases hlift ⟨v, true⟩ d₁ hd₁w with ⟨C₁', hsub₁, d₁', hd₁'w⟩
          by_cases h0 : (⟨v, true⟩ : Lit) ∈ C₀'
          · by_cases h1 : (⟨v, false⟩ : Lit) ∈ C₁'
            · have hres_empty : C₀'.erase ⟨v, true⟩ ∪ C₁'.erase ⟨v, false⟩ = ∅ := by
                ext x
                simp only [Finset.mem_union, Finset.mem_erase, Finset.notMem_empty, iff_false]
                rintro (⟨hne, hx⟩ | ⟨hne, hx⟩)
                · have := hsub₀ hx
                  simp [negLit] at this
                  exact hne this
                · have := hsub₁ hx
                  simp [negLit] at this
                  exact hne this
              refine ⟨hres_empty ▸ TreeResDerivation.resolve v h0 h1 d₀' d₁', ?_⟩
              rw [TreeResDerivation.width_cast]
              simp only [TreeResDerivation.width, hres_empty, clauseWidth, Finset.card_empty]
              exact max_le (Nat.zero_le _) (max_le hd₀'w hd₁'w)
            · have hC₁_empty : C₁' = ∅ := by
                ext x
                simp only [Finset.notMem_empty, iff_false]
                intro hx
                have := hsub₁ hx
                simp [negLit] at this
                exact h1 (this ▸ hx)
              exact ⟨hC₁_empty ▸ d₁', by rw [TreeResDerivation.width_cast]; exact hd₁'w⟩
          · have hC₀_empty : C₀' = ∅ := by
              ext x
              simp only [Finset.notMem_empty, iff_false]
              intro hx
              have := hsub₀ hx
              simp [negLit] at this
              exact h0 (this ▸ hx)
            exact ⟨hC₀_empty ▸ d₀', by rw [TreeResDerivation.width_cast]; exact hd₀'w⟩
  exact hmain (cnfVars F).card F le_rfl hunsat

/-- Refutational completeness of tree-like Resolution. -/
theorem resolution_complete_tree {F : ResCNF} (hunsat : ¬ CNFSatisfiable F) :
    Nonempty (TreeResDerivation F ∅) :=
  let ⟨d, _⟩ := resolution_complete_tree_with_width F hunsat
  ⟨d⟩

/-- Refutational completeness of DAG-like Resolution. -/
theorem resolution_complete {F : ResCNF} (hunsat : ¬ CNFSatisfiable F) :
    Nonempty (ResRefutation F) :=
  let ⟨d, _⟩ := resolution_complete_tree_with_width F hunsat
  ⟨d.toResRefutation⟩

/-- Soundness and refutational completeness of DAG-like Resolution for `CookLevin.CNF`. -/
theorem cnf_unsatisfiable_iff_refutable (φ : CNF) :
    ¬ φ.Satisfiable ↔ Nonempty (ResRefutation (toResCNF φ)) := by
  rw [← toResCNF_satisfiable_iff]
  exact ⟨resolution_complete, fun ⟨π⟩ => π.unsatisfiable⟩

/-- Soundness and refutational completeness of tree-like Resolution for `CookLevin.CNF`. -/
theorem cnf_unsatisfiable_iff_tree_refutable (φ : CNF) :
    ¬ φ.Satisfiable ↔ Nonempty (TreeResDerivation (toResCNF φ) ∅) := by
  rw [← toResCNF_satisfiable_iff]
  exact ⟨resolution_complete_tree, fun ⟨d⟩ => d.unsatisfiable⟩

/-! ### Minimum Resolution refutation width -/

/-- Minimum width of a DAG-like Resolution refutation of `F` (defined as `0` when `F` is
satisfiable). -/
noncomputable def minResWidth (F : ResCNF) : ℕ :=
  open Classical in
  if h : ∃ w : ℕ, ∃ π : ResRefutation F, π.width = w then Nat.find h else 0

lemma minResWidth_le {F : ResCNF} (π : ResRefutation F) : minResWidth F ≤ π.width := by
  classical
  have hex : ∃ w : ℕ, ∃ π' : ResRefutation F, π'.width = w := ⟨π.width, π, rfl⟩
  unfold minResWidth
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨π, rfl⟩

lemma exists_refutation_of_minResWidth {F : ResCNF} (hunsat : ¬ CNFSatisfiable F) :
    ∃ π : ResRefutation F, π.width = minResWidth F := by
  classical
  rcases resolution_complete hunsat with ⟨π₀⟩
  have hex : ∃ w : ℕ, ∃ π' : ResRefutation F, π'.width = w := ⟨π₀.width, π₀, rfl⟩
  unfold minResWidth
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

lemma le_minResWidth {F : ResCNF} (hunsat : ¬ CNFSatisfiable F) {w : ℕ}
    (h : ∀ π : ResRefutation F, w ≤ π.width) : w ≤ minResWidth F := by
  rcases exists_refutation_of_minResWidth hunsat with ⟨π, hπ⟩
  rw [← hπ]
  exact h π

/-- Every unsatisfiable `ResCNF` has a Resolution refutation of width at most `(cnfVars F).card`. -/
theorem minResWidth_le_vars_card {F : ResCNF} (hunsat : ¬ CNFSatisfiable F) :
    minResWidth F ≤ (cnfVars F).card := by
  rcases resolution_complete_tree_with_width F hunsat with ⟨d, hdw⟩
  have h1 : d.toResRefutation.width ≤ d.width := d.toResDerivation.2.2.2.1
  exact le_trans (minResWidth_le d.toResRefutation) (le_trans h1 hdw)

/-- Width monotonicity under literal restriction: `w(F|_ℓ ⊢ ⊥) ≤ w(F ⊢ ⊥)`. -/
lemma minResWidth_restrict_le {F : ResCNF} (ℓ : Lit) (hunsat : ¬ CNFSatisfiable F) :
    minResWidth (restrictCNF ℓ F) ≤ minResWidth F := by
  rcases exists_refutation_of_minResWidth hunsat with ⟨π, hπ⟩
  rw [← hπ]
  exact le_trans (minResWidth_le (π.restrict ℓ)) (π.toResDerivation.restrict_width_le ℓ)

end TruthMines.Core.Complexity.ProofComplexity
