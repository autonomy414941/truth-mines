module

public import TruthMines.Core.Complexity.SubexponentialSAT.Sparsification
public import TruthMines.Core.Complexity.SubexponentialSAT.LayoutRate
public import TruthMines.Core.Complexity.CookLevin.CNF

/-! The preceding set-family and incidence algorithms apply to the actual
canonical CNF language of Cook--Levin. Variables are indexed by their
distinct original names; no assumption on the largest numeric variable
name is needed. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical
open Finset CookLevin Sparsification

/-- Exactly the distinct variable names occurring in the native CNF. -/
def usedVariables (φ : CNF) : Finset ℕ :=
  φ.flatten.toFinset.image Lit.var

lemma var_mem_usedVariables {φ : CNF} {c : Clause} {l : Lit}
    (hc : c ∈ φ) (hl : l ∈ c) : l.var ∈ usedVariables φ := by
  exact mem_image.mpr ⟨l, List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨c, hc, hl⟩), rfl⟩

abbrev NativeVariables (φ : CNF) := ↥(usedVariables φ)

def nativeLiteral (φ : CNF) (c : {c : Clause // c ∈ φ.toFinset})
    (l : {l : Lit // l ∈ c.1.toFinset}) : NativeVariables φ × Bool :=
  (⟨l.1.var, var_mem_usedVariables (List.mem_toFinset.mp c.2) (List.mem_toFinset.mp l.2)⟩, l.1.pos)

def nativeClause (φ : CNF) (c : {c : Clause // c ∈ φ.toFinset}) :
    Finset (NativeVariables φ × Bool) :=
  c.1.toFinset.attach.image (nativeLiteral φ c)

/-- Removing duplicate literals and duplicate clauses preserves the
actual satisfaction relation. -/
def nativeClauseFamily (φ : CNF) : ClauseFamily (NativeVariables φ × Bool) :=
  φ.toFinset.attach.image (nativeClause φ)

noncomputable def trueLiterals {V : Type*} [Fintype V] (x : V → Bool) : Finset (V × Bool) :=
  univ.filter (fun v => x v.1 = v.2)

def extendNative (φ : CNF) (x : NativeVariables φ → Bool) (v : ℕ) : Bool :=
  if h : v ∈ usedVariables φ then x ⟨v, h⟩ else false

private lemma litEval_eq_true_iff (x : ℕ → Bool) (l : Lit) :
    l.eval x = true ↔ x l.var = l.pos := by
  cases hp : l.pos <;> cases hx : x l.var <;> simp [Lit.eval, hp, hx]

theorem nativeClauseFamily_width (φ : CNF) (k : ℕ)
    (hk : ∀ c ∈ φ, c.length ≤ k) :
    ∀ c ∈ nativeClauseFamily φ, c.card ≤ k := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
  unfold nativeClause
  exact (card_image_le).trans ((by rw [card_attach] : d.1.toFinset.attach.card ≤ d.1.toFinset.card).trans
    ((List.toFinset_card_le _).trans (hk _ (List.mem_toFinset.mp d.2))))

theorem nativeClauseFamily_covers (φ : CNF) (x : NativeVariables φ → Bool) :
    Covers (nativeClauseFamily φ) (trueLiterals x) ↔ φ.eval (extendNative φ x) = true := by
  classical
  rw [show φ.eval (extendNative φ x) = true ↔
      ∀ c ∈ φ, ∃ l ∈ c, (extendNative φ x) l.var = l.pos from by
    unfold CNF.eval
    simp [List.all_eq_true, Clause.eval, List.any_eq_true, litEval_eq_true_iff]]
  constructor
  · intro h c hc
    let d : {c : Clause // c ∈ φ.toFinset} := ⟨c, List.mem_toFinset.mpr hc⟩
    obtain ⟨z, hz, hzx⟩ := h (nativeClause φ d)
      (mem_image.mpr ⟨d, mem_attach _ _, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hz
    refine ⟨l.1, List.mem_toFinset.mp l.2, ?_⟩
    have he := (mem_filter.mp hzx).2
    simpa [nativeLiteral, extendNative, var_mem_usedVariables hc (List.mem_toFinset.mp l.2)] using he
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
    obtain ⟨l, hl, hx⟩ := h d.1 (List.mem_toFinset.mp d.2)
    let l' : {l : Lit // l ∈ d.1.toFinset} := ⟨l, List.mem_toFinset.mpr hl⟩
    refine ⟨nativeLiteral φ d l', mem_image.mpr ⟨l', mem_attach _ _, rfl⟩, ?_⟩
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [nativeLiteral, l', extendNative,
      var_mem_usedVariables (List.mem_toFinset.mp d.2) hl] using hx

private lemma clause_eval_congr (c : Clause) {x y : ℕ → Bool}
    (h : ∀ l ∈ c, x l.var = y l.var) : c.eval x = c.eval y := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      unfold Clause.eval
      rw [List.any_cons, List.any_cons, show l.eval x = l.eval y from by
        unfold Lit.eval
        rw [h l List.mem_cons_self]]
      exact congrArg (fun b => l.eval y || b) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private lemma nativeEval_congr (φ : CNF) {x y : ℕ → Bool}
    (h : ∀ v ∈ usedVariables φ, x v = y v) : φ.eval x = φ.eval y := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
      unfold CNF.eval
      rw [List.all_cons, List.all_cons, clause_eval_congr c (fun l hl =>
        h l.var (var_mem_usedVariables List.mem_cons_self hl))]
      exact congrArg (fun b => c.eval y && b) (ih (fun v hv =>
        h v (by
          obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
          obtain ⟨d, hd, hld⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hl)
          exact var_mem_usedVariables (List.mem_cons_of_mem _ hd) hld)))

theorem native_satisfiable_iff (φ : CNF) :
    φ.Satisfiable ↔ ∃ x : NativeVariables φ → Bool,
      Covers (nativeClauseFamily φ) (trueLiterals x) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun v => x v.1, (nativeClauseFamily_covers φ _).mpr ?_⟩
    rw [nativeEval_congr φ (y := x) (fun v hv => by simp [extendNative, hv]), hx]
  · rintro ⟨x, hx⟩
    exact ⟨extendNative φ x, (nativeClauseFamily_covers φ x).mp hx⟩

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev ClauseIndex (G : ClauseFamily (V × Bool)) := ↥G
abbrev LiteralIndex (G : ClauseFamily (V × Bool)) := Σ c : ClauseIndex G, ↥c.1

/-- The exact incidence system of a finite clause family, with each
distinct literal occurrence represented by its actual slot. -/
def familyIncidences (G : ClauseFamily (V × Bool)) :
    ClauseIncidenceSystem V (ClauseIndex G) (LiteralIndex G) where
  variableOf i := i.2.1.1
  clauseOf i := i.1
  positive i := i.2.1.2
  dummy _ := false

omit [DecidableEq V] in
theorem familyIncidences_satisfied (G : ClauseFamily (V × Bool)) (x : V → Bool) :
    satisfied (familyIncidences G) x ↔ Covers G (trueLiterals x) := by
  constructor
  · intro h c hc
    obtain hfalse | ⟨i, hi, he⟩ := h ⟨c, hc⟩
    · contradiction
    · rcases i with ⟨d, l⟩
      change d = ⟨c, hc⟩ at hi
      subst d
      exact ⟨l.1, l.2, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  · intro h e
    obtain ⟨l, hl, hx⟩ := h e.1 e.2
    exact Or.inr ⟨⟨e, ⟨l, hl⟩⟩, rfl, (mem_filter.mp hx).2⟩

omit [Fintype V] in
/-- The exact clause width equals the corresponding incidence fiber. -/
theorem familyIncidences_factor_card (G : ClauseFamily (V × Bool)) (c : ClauseIndex G) :
    (univ.filter fun i : LiteralIndex G => (familyIncidences G).clauseOf i = c).card =
      c.1.card := by
  rw [← Fintype.card_subtype]
  let e : {i : LiteralIndex G // (familyIncidences G).clauseOf i = c} ≃ ↥c.1 :=
    { toFun := fun i => (show i.1.1 = c from i.2) ▸ i.1.2
      invFun := fun l => ⟨⟨c, l⟩, rfl⟩
      left_inv := fun i => by rcases i with ⟨⟨j, l⟩, hj⟩; change j = c at hj; subst j; rfl
      right_inv := fun l => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

omit [Fintype V] in
/-- If each signed literal appears in at most C clauses, each variable
has at most 2C incidences, even if both signs occur in a clause. -/
theorem familyIncidences_variable_card (G : ClauseFamily (V × Bool)) (C : ℕ)
    (hC : ∀ l : V × Bool, (G.filter fun c => l ∈ c).card ≤ C) (v : V) :
    (univ.filter fun i : LiteralIndex G => (familyIncidences G).variableOf i = v).card ≤ 2 * C := by
  classical
  rw [← Fintype.card_subtype]
  let e : {i : LiteralIndex G // (familyIncidences G).variableOf i = v} ≃
      Σ b : Bool, ↥(G.filter fun c => (v, b) ∈ c) :=
    { toFun := fun i => ⟨i.1.2.1.2, ⟨i.1.1.1, mem_filter.mpr ⟨i.1.1.2, by
        have he : (v, i.1.2.1.2) = i.1.2.1 := Prod.ext (show i.1.2.1.1 = v from i.2).symm rfl
        rw [he]
        exact i.1.2.2⟩⟩⟩
      invFun := fun i => ⟨⟨⟨i.2.1, (mem_filter.mp i.2.2).1⟩,
        ⟨(v, i.1), (mem_filter.mp i.2.2).2⟩⟩, rfl⟩
      left_inv := fun i => by
        rcases i with ⟨⟨c, ⟨⟨x, b⟩, hx⟩⟩, hv⟩
        change x = v at hv
        subst x
        rfl
      right_inv := fun i => by rcases i with ⟨b, c⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact (sum_le_sum (fun b _ => hC (v, b))).trans_eq (by simp)

theorem familyIncidences_card (G : ClauseFamily (V × Bool)) (C : ℕ)
    (hC : ∀ l : V × Bool, (G.filter fun c => l ∈ c).card ≤ C) :
    Fintype.card (LiteralIndex G) ≤ (2 * C) * Fintype.card V := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (LiteralIndex G))
    (univ : Finset V) (familyIncidences G).variableOf
  simp only [mem_univ, filter_true, card_univ] at h
  rw [← h]
  calc
    _ ≤ ∑ _ : V, 2 * C := sum_le_sum (fun v _ => familyIncidences_variable_card G C hC v)
    _ = _ := by simp [Nat.mul_comm]

end TruthMines.Core.Complexity.SubexponentialSAT

