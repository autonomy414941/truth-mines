module

public import TruthMines.Core.Complexity.Sparsification.Theorem
public import TruthMines.Core.Complexity.ProofComplexity.Resolution

/-! The preceding set-family theorem applies to the actual
canonical CNF language of Cook--Levin. Variables are indexed by their
distinct original names; no assumption on the largest numeric variable
name is needed. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.Sparsification

open scoped BigOperators Classical
open Finset CookLevin ProofComplexity

/-- The existing Resolution variable support of the native CNF. -/
abbrev usedVariables (φ : CNF) : Finset ℕ := cnfVars (toResCNF φ)

theorem mem_usedVariables_iff {φ : CNF} {v : ℕ} :
    v ∈ usedVariables φ ↔ ∃ c ∈ φ, ∃ l ∈ c, l.var = v := by
  simp only [usedVariables, cnfVars, mem_biUnion, toResCNF, List.mem_toFinset,
    List.mem_map, clauseVars, mem_image, toResClause]
  constructor
  · rintro ⟨C, ⟨c, hc, rfl⟩, l, hl, he⟩
    exact ⟨c, hc, l, List.mem_toFinset.mp hl, he⟩
  · rintro ⟨c, hc, l, hl, he⟩
    exact ⟨c.toFinset, ⟨c, hc, rfl⟩, l, List.mem_toFinset.mpr hl, he⟩

lemma var_mem_usedVariables {φ : CNF} {c : Clause} {l : Lit}
    (hc : c ∈ φ) (hl : l ∈ c) : l.var ∈ usedVariables φ :=
  mem_usedVariables_iff.mpr ⟨c, hc, l, hl, rfl⟩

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

/-- Forgetting the finite support restriction recovers exactly the
existing Resolution clause-set representation. -/
theorem nativeClause_restore (φ : CNF) (c : {c : Clause // c ∈ φ.toFinset}) :
    (nativeClause φ c).image (fun l => Lit.mk l.1.1 l.2) = toResClause c.1 := by
  ext l
  constructor
  · intro hl
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    rcases q with ⟨⟨v,b⟩, hq0⟩
    exact hq0
  · intro hl
    let q : {l : Lit // l ∈ c.1.toFinset} := ⟨l, hl⟩
    refine mem_image.mpr ⟨nativeLiteral φ c q, mem_image.mpr ⟨q, mem_attach _ _, rfl⟩, ?_⟩
    cases l
    rfl

theorem nativeClauseFamily_restore (φ : CNF) :
    (nativeClauseFamily φ).image (fun c => c.image (fun l => Lit.mk l.1.1 l.2)) =
      toResCNF φ := by
  ext c
  constructor
  · intro hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    rw [nativeClause_restore]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q.1, List.mem_toFinset.mp q.2, rfl⟩)
  · intro hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    let q' : {c : Clause // c ∈ φ.toFinset} := ⟨q, List.mem_toFinset.mpr hq⟩
    exact mem_image.mpr ⟨nativeClause φ q', mem_image.mpr ⟨q', mem_attach _ _, rfl⟩,
      nativeClause_restore φ q'⟩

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
          obtain ⟨d, hd, l, hld, rfl⟩ := mem_usedVariables_iff.mp hv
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


/-- Interpret a restricted literal family as a native CNF using the
original numeric variable names. -/
noncomputable def familyToCNF (φ : CNF) (G : ClauseFamily (NativeVariables φ × Bool)) : CNF :=
  G.toList.map fun c => c.toList.map fun l => Lit.mk l.1.1 l.2

theorem familyToCNF_support (φ : CNF) (G : ClauseFamily (NativeVariables φ × Bool)) :
    usedVariables (familyToCNF φ G) ⊆ usedVariables φ := by
  intro v hv
  obtain ⟨c, hc, l, hl, he⟩ := mem_usedVariables_iff.mp hv
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  exact he ▸ p.1.2

theorem familyToCNF_covers (φ : CNF) (G : ClauseFamily (NativeVariables φ × Bool))
    (x : ℕ → Bool) :
    (familyToCNF φ G).eval x = true ↔ Covers G (trueLiterals (fun v => x v.1)) := by
  classical
  simp only [familyToCNF, CNF.eval, List.all_eq_true, List.mem_map, Finset.mem_toList,
    Clause.eval, List.any_eq_true, litEval_eq_true_iff]
  constructor
  · intro hh c hc
    obtain ⟨l, hl, hxl⟩ := hh _ ⟨c, hc, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    exact ⟨p, Finset.mem_toList.mp hp, mem_filter.mpr ⟨mem_univ _, hxl⟩⟩
  · rintro hh _ ⟨c, hc, rfl⟩
    obtain ⟨p, hp, hl⟩ := hh c hc
    exact ⟨_, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩, (mem_filter.mp hl).2⟩

theorem familyToCNF_width (φ : CNF) (G : ClauseFamily (NativeVariables φ × Bool)) (k : ℕ)
    (hw : ∀ c ∈ G, c.card ≤ k) :
    ∀ c ∈ familyToCNF φ G, c.length ≤ k := by
  intro c hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  simpa using hw p (Finset.mem_toList.mp hp)

theorem familyToCNF_length (φ : CNF) (G : ClauseFamily (NativeVariables φ × Bool)) :
    (familyToCNF φ G).length = G.card := by simp [familyToCNF]

theorem nativeClauseFamily_covers_restrict (φ : CNF) (x : ℕ → Bool) :
    Covers (nativeClauseFamily φ) (trueLiterals (fun v => x v.1)) ↔ φ.eval x = true := by
  rw [nativeClauseFamily_covers, nativeEval_congr φ (y := x)]
  intro v hv
  simp [extendNative, hv]


/-- The restriction relation is preserved under the native CNF
translation, including arbitrary multiplicities in the old clause. -/
theorem familyToCNF_restriction (φ : CNF) (G : ClauseFamily (NativeVariables φ × Bool))
    (h : IsRestriction (nativeClauseFamily φ) G) :
    ∀ c ∈ φ, ∃ d ∈ familyToCNF φ G, ∀ l ∈ d, l ∈ c := by
  intro c hc
  let c' : {c : Clause // c ∈ φ.toFinset} := ⟨c, List.mem_toFinset.mpr hc⟩
  obtain ⟨d, hd, hdc⟩ := h (nativeClause φ c') (mem_image.mpr ⟨c', mem_attach _ _, rfl⟩)
  refine ⟨d.toList.map (fun l => Lit.mk l.1.1 l.2), List.mem_map.mpr ⟨d, mem_toList.mpr hd, rfl⟩, ?_⟩
  intro l hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  obtain ⟨l', hl', he⟩ := mem_image.mp (hdc (mem_toList.mp hp))
  have he' : Lit.mk p.1.1 p.2 = l'.1 := by
    rw [← he]
    rcases l' with ⟨⟨v,b⟩, hv⟩
    rfl
  rw [he']
  exact List.mem_toFinset.mp l'.2

/-- Actual number of output clauses containing a given variable,
counting list occurrences of clauses, not just distinct clauses. -/
theorem familyToCNF_occurrence (φ : CNF) (G : ClauseFamily (NativeVariables φ × Bool)) (C : ℕ)
    (hC : ∀ l : NativeVariables φ × Bool, (G.filter fun c => l ∈ c).card ≤ C) (v : ℕ) :
    ((familyToCNF φ G).filter (fun c => c.any fun l => l.var == v)).length ≤ 2 * C := by
  classical
  let q : Finset (NativeVariables φ × Bool) → Bool := fun c =>
    (c.toList.map fun l => Lit.mk l.1.1 l.2).any (fun l => l.var == v)
  let H := G.filter (fun c => ∃ l ∈ c, l.1.1 = v)
  have he : ((familyToCNF φ G).filter (fun c => c.any fun l => l.var == v)).length = H.card := by
    unfold familyToCNF
    rw [List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup (G.nodup_toList.filter _), List.toFinset_filter,
      Finset.toList_toFinset]
    congr 1
    ext c
    simp [H, List.any_eq_true]
  rw [he]
  by_cases hv : v ∈ usedVariables φ
  · let v' : NativeVariables φ := ⟨v, hv⟩
    have hs : H ⊆ (G.filter fun c => (v', true) ∈ c) ∪ (G.filter fun c => (v', false) ∈ c) := by
      intro c hc
      obtain ⟨l, hl, he⟩ := (mem_filter.mp hc).2
      have heq : l.1 = v' := Subtype.ext he
      have hbase := (mem_filter.mp hc).1
      rcases l with ⟨w, b⟩
      change w = v' at heq
      subst w
      cases b
      · exact mem_union_right _ (mem_filter.mpr ⟨hbase, hl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hbase, hl⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (by simpa [two_mul] using Nat.add_le_add (hC (v', true)) (hC (v', false))))
  · have he : H = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro c hc ⟨l, hl, he⟩
      exact hv (he ▸ l.1.2)
    simp [he]

/-- The native CNF form of IPZ Corollary 1, preserving the truth value
for each actual assignment and returning linear-size bounded-width
formulas. The rate is measured per distinct used variable, not by
the largest numeric variable name. -/
theorem ipz_native_cnf (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ φ : CNF, (∀ c ∈ φ, c.length ≤ k) →
      ∃ L : List CNF,
        (L.length : ℝ) ≤ Real.exp (ε * (usedVariables φ).card) ∧
        (∀ ψ ∈ L, ψ.length ≤ C * (usedVariables φ).card ∧
          (∀ c ∈ ψ, c.length ≤ k) ∧
          usedVariables ψ ⊆ usedVariables φ ∧
          (∀ c ∈ φ, ∃ d ∈ ψ, ∀ l ∈ d, l ∈ c) ∧
          ∀ v : ℕ, (ψ.filter (fun c => c.any fun l => l.var == v)).length ≤ C) ∧
        ∀ x : ℕ → Bool, φ.eval x = true ↔ ∃ ψ ∈ L, ψ.eval x = true := by
  obtain ⟨C, h⟩ := ipz_sparsification k (ε / 2) (by positivity)
  refine ⟨2 * C, fun φ hw => ?_⟩
  obtain ⟨L, hL, hspec, hc⟩ := h (NativeVariables φ × Bool) (nativeClauseFamily φ)
    (nativeClauseFamily_width φ k hw)
  refine ⟨L.map (familyToCNF φ), ?_, ?_, ?_⟩
  · simp only [List.length_map]
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat] at hL
    exact hL.trans_eq (by congr 1; ring)
  · intro ψ hψ
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hψ
    have hh := hspec G hG
    refine ⟨?_, familyToCNF_width φ G k hh.2.2.1,
      familyToCNF_support φ G, familyToCNF_restriction φ G hh.1, familyToCNF_occurrence φ G C hh.2.2.2⟩
    rw [familyToCNF_length]
    simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hh.2.1
  · intro x
    rw [← nativeClauseFamily_covers_restrict, hc]
    simp only [List.mem_map]
    constructor
    · rintro ⟨G, hG, hx⟩
      exact ⟨familyToCNF φ G, ⟨G, hG, rfl⟩, (familyToCNF_covers φ G x).mpr hx⟩
    · rintro ⟨ψ, ⟨G, hG, rfl⟩, hx⟩
      exact ⟨G, hG, (familyToCNF_covers φ G x).mp hx⟩

end TruthMines.Core.Complexity.Sparsification
