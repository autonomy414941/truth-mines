module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import TruthMines.Core.Complexity.SwitchingLemma.Restriction

/-!
# DNFs, CNFs, decision trees, and parity

Terms (conjunctions of literals), clauses (disjunctions of literals), `k`-DNFs, `k`-CNFs, De Morgan
duality between DNFs and CNFs, Boolean decision trees with exact conversion to width-`d` DNFs and
CNFs, and the parity function on `n` Boolean variables together with the proof that parity on more
than `k` free variables cannot be computed by any width-`k` DNF or width-`k` CNF.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.SwitchingLemma

variable {n : ℕ}

/-! ### Terms, clauses, DNFs, and CNFs -/

/-- A term (conjunction of literals), represented by the partial assignment that satisfies it. -/
def evalTerm (T : Restriction n) (x : Fin n → Bool) : Bool :=
  decide (∀ i b, T i = some b → x i = b)

/-- A term `T` is falsified by restriction `ρ` when some variable is assigned opposite values. -/
def falsified (T ρ : Restriction n) : Prop :=
  ∃ i b, T i = some b ∧ ρ i = some (!b)

instance (T ρ : Restriction n) : Decidable (falsified T ρ) :=
  inferInstanceAs (Decidable (∃ i b, T i = some b ∧ ρ i = some (!b)))

/-- The free variables of `ρ` that appear as literals in `T`. -/
def freeLits (T ρ : Restriction n) : Finset (Fin n) :=
  (support T).filter fun i => ρ i = none

@[simp]
lemma mem_freeLits {T ρ : Restriction n} {i : Fin n} :
    i ∈ freeLits T ρ ↔ (T i).isSome ∧ ρ i = none := by
  simp [freeLits]

lemma freeLits_subset_support (T ρ : Restriction n) : freeLits T ρ ⊆ support T :=
  Finset.filter_subset _ _

lemma freeLits_subset_freeVars (T ρ : Restriction n) : freeLits T ρ ⊆ freeVars ρ := by
  intro i hi
  exact mem_freeVars.mpr (mem_freeLits.mp hi).2

lemma evalTerm_apply_of_restricts {T ρ : Restriction n} (h : restricts T ρ) (x : Fin n → Bool) :
    evalTerm T (apply ρ x) = true := by
  simp only [evalTerm, decide_eq_true_eq]
  intro i b hi
  exact apply_of_some (h i b hi)

lemma evalTerm_apply_of_falsified {T ρ : Restriction n} (h : falsified T ρ) (x : Fin n → Bool) :
    evalTerm T (apply ρ x) = false := by
  rcases h with ⟨i, b, hT, hρ⟩
  simp only [evalTerm, decide_eq_false_iff_not]
  intro hall
  have hx := hall i b hT
  rw [apply_of_some hρ] at hx
  cases b <;> simp at hx

lemma falsified_of_restricts {T ρ σ : Restriction n} (hf : falsified T ρ) (hr : restricts ρ σ) :
    falsified T σ := by
  rcases hf with ⟨i, b, hT, hρ⟩
  exact ⟨i, b, hT, hr i (!b) hρ⟩

lemma restricts_of_not_falsified_of_freeLits_empty {T ρ : Restriction n}
    (hnf : ¬ falsified T ρ) (he : freeLits T ρ = ∅) : restricts T ρ := by
  intro i b hT
  have hne : ρ i ≠ none := fun hn => by
    have : i ∈ freeLits T ρ := mem_freeLits.mpr ⟨by simp [hT], hn⟩
    simp [he] at this
  cases hρ : ρ i with
  | none => exact absurd hρ hne
  | some c =>
    cases hb : b <;> cases hc : c
    · rfl
    · exfalso; exact hnf ⟨i, false, hb ▸ hT, by simp [hρ, hc]⟩
    · exfalso; exact hnf ⟨i, true, hb ▸ hT, by simp [hρ, hc]⟩
    · rfl

lemma not_falsified_override_self {T ρ σ : Restriction n}
    (hnf : ¬ falsified T ρ) (hr : restricts ρ σ) :
    ¬ falsified T (override σ T (freeLits T ρ)) := by
  rintro ⟨i, b, hT, hσ⟩
  by_cases hi : i ∈ freeLits T ρ
  · simp [override, hi, hT] at hσ
  · have hρne : ρ i ≠ none := fun hn => hi (mem_freeLits.mpr ⟨by simp [hT], hn⟩)
    cases hρ : ρ i with
    | none => exact absurd hρ hρne
    | some c =>
      have hc : c = b := by
        cases hb : b <;> cases hc' : c
        · rfl
        · exfalso; exact hnf ⟨i, false, hb ▸ hT, by simp [hρ, hc']⟩
        · exfalso; exact hnf ⟨i, true, hb ▸ hT, by simp [hρ, hc']⟩
        · rfl
      subst hc
      have := hr i c hρ
      simp [override, hi, this] at hσ

lemma falsified_of_not_restricts_setAll {T ρ : Restriction n} {α : Fin n → Bool}
    (hnf : ¬ falsified T ρ) (hnr : ¬ restricts T (setAll ρ (freeLits T ρ) α)) :
    falsified T (setAll ρ (freeLits T ρ) α) := by
  simp only [restricts, not_forall] at hnr
  rcases hnr with ⟨i, b, hT, hne⟩
  by_cases hi : i ∈ freeLits T ρ
  · simp [setAll, hi] at hne
    have hα : α i = !b := by
      cases b <;> cases h : α i <;> simp [h] at hne ⊢
    exact ⟨i, b, hT, by simp [setAll, hi, hα]⟩
  · have hρne : ρ i ≠ none := fun hn => hi (mem_freeLits.mpr ⟨by simp [hT], hn⟩)
    cases hρ : ρ i with
    | none => exact absurd hρ hρne
    | some c =>
      have hc : c = b := by
        cases hb : b <;> cases hc' : c
        · rfl
        · exfalso; exact hnf ⟨i, false, hb ▸ hT, by simp [hρ, hc']⟩
        · exfalso; exact hnf ⟨i, true, hb ▸ hT, by simp [hρ, hc']⟩
        · rfl
      subst hc
      simp [setAll, hi, hρ] at hne

/-- Negate every literal in a partial assignment (De Morgan dual between a term and a clause). -/
def negTerm (T : Restriction n) : Restriction n :=
  fun i => (T i).map (!·)

@[simp]
lemma negTerm_negTerm (T : Restriction n) : negTerm (negTerm T) = T := by
  funext i
  cases h : T i <;> simp [negTerm, h]

@[simp]
lemma support_negTerm (T : Restriction n) : support (negTerm T) = support T := by
  ext i
  cases h : T i <;> simp [support, negTerm, h]

/-- A clause (disjunction of literals), satisfied when some literal matches `x`. -/
def evalClause (C : Restriction n) (x : Fin n → Bool) : Bool :=
  decide (∃ i b, C i = some b ∧ x i = b)

lemma evalClause_eq_not_evalTerm (C : Restriction n) (x : Fin n → Bool) :
    evalClause C x = !evalTerm (negTerm C) x := by
  have hiff : (∃ i b, C i = some b ∧ x i = b) ↔
      ¬ ∀ i b, negTerm C i = some b → x i = b := by
    constructor
    · rintro ⟨i, b, hC, hx⟩ hall
      have := hall i (!b) (by simp [negTerm, hC])
      rw [hx] at this
      cases b <;> simp at this
    · intro hnot
      push Not at hnot
      rcases hnot with ⟨i, b, hneg, hne⟩
      cases hC : C i with
      | none => simp [negTerm, hC] at hneg
      | some c =>
        simp [negTerm, hC] at hneg
        refine ⟨i, c, hC, ?_⟩
        cases c <;> cases b <;> cases hx : x i <;> simp [hx] at hneg hne ⊢
  rw [evalClause, evalTerm]
  by_cases h : ∀ i b, negTerm C i = some b → x i = b
  · have h1 : ¬ ∃ i b, C i = some b ∧ x i = b := fun he => hiff.mp he h
    have h2 : decide (∀ i b, negTerm C i = some b → x i = b) = true := decide_eq_true h
    rw [decide_eq_false h1, h2]
    rfl
  · have h1 : ∃ i b, C i = some b ∧ x i = b := hiff.mpr h
    have h2 : decide (∀ i b, negTerm C i = some b → x i = b) = false := decide_eq_false h
    rw [decide_eq_true h1, h2]
    rfl

/-- A DNF formula: a list of terms (disjunction of conjunctions). -/
abbrev DNF (n : ℕ) : Type := List (Restriction n)

/-- A CNF formula: a list of clauses (conjunction of disjunctions). -/
abbrev CNF (n : ℕ) : Type := List (Restriction n)

/-- Evaluation of a DNF formula. -/
def evalDNF (F : DNF n) (x : Fin n → Bool) : Bool :=
  F.any fun T => evalTerm T x

/-- Evaluation of a CNF formula. -/
def evalCNF (G : CNF n) (x : Fin n → Bool) : Bool :=
  G.all fun C => evalClause C x

/-- Width bound: every term (or clause) mentions at most `k` variables. -/
def HasWidth (F : DNF n) (k : ℕ) : Prop :=
  ∀ T ∈ F, (support T).card ≤ k

lemma hasWidth_mono {F : DNF n} {k k' : ℕ} (h : HasWidth F k) (hkk : k ≤ k') :
    HasWidth F k' :=
  fun T hT => (h T hT).trans hkk

lemma hasWidth_cons {T : Restriction n} {F : DNF n} {k : ℕ} (h : HasWidth (T :: F) k) :
    (support T).card ≤ k ∧ HasWidth F k :=
  ⟨h T (by simp), fun T' hT' => h T' (List.mem_cons_of_mem T hT')⟩

/-- De Morgan dual of a CNF as a DNF: `evalCNF G x = !evalDNF (dualDNF G) x`. -/
def dualDNF (G : CNF n) : DNF n :=
  G.map negTerm

lemma evalCNF_eq_not_evalDNF_dualDNF (G : CNF n) (x : Fin n → Bool) :
    evalCNF G x = !evalDNF (dualDNF G) x := by
  induction G with
  | nil => simp [evalCNF, evalDNF, dualDNF]
  | cons C G ih =>
    change (evalClause C x && evalCNF G x) = !(evalTerm (negTerm C) x || evalDNF (dualDNF G) x)
    rw [evalClause_eq_not_evalTerm, ih, Bool.not_or]

lemma hasWidth_dualDNF {G : CNF n} {k : ℕ} (h : HasWidth G k) : HasWidth (dualDNF G) k := by
  intro T hT
  rcases List.mem_map.mp hT with ⟨C, hC, rfl⟩
  rw [support_negTerm]
  exact h C hC

lemma evalDNF_append (F₁ F₂ : DNF n) (x : Fin n → Bool) :
    evalDNF (F₁ ++ F₂) x = (evalDNF F₁ x || evalDNF F₂ x) := by
  simp [evalDNF, List.any_append]

lemma hasWidth_append {F₁ F₂ : DNF n} {k : ℕ} (h₁ : HasWidth F₁ k) (h₂ : HasWidth F₂ k) :
    HasWidth (F₁ ++ F₂) k := by
  intro T hT
  rcases List.mem_append.mp hT with h | h
  · exact h₁ T h
  · exact h₂ T h

/-! ### Boolean decision trees and DNF/CNF conversion -/

/-- A Boolean decision tree on `n` variables. -/
inductive DT (n : ℕ) : Type
  | leaf (b : Bool) : DT n
  | query (i : Fin n) (yes no : DT n) : DT n

namespace DT

/-- Evaluate a decision tree on input `x` (`yes` branch when `x i = true`, `no` when `false`). -/
def eval : DT n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .query i yes no, x => if x i then yes.eval x else no.eval x

/-- Depth (longest root-to-leaf query path length) of a decision tree. -/
def depth : DT n → ℕ
  | .leaf _ => 0
  | .query _ yes no => max yes.depth no.depth + 1

/-- Negate the outputs at all leaves of a decision tree, preserving its depth. -/
def negate : DT n → DT n
  | .leaf b => .leaf (!b)
  | .query i yes no => .query i yes.negate no.negate

@[simp]
lemma eval_negate (t : DT n) (x : Fin n → Bool) : t.negate.eval x = !t.eval x := by
  induction t with
  | leaf b => simp [negate, eval]
  | query i yes no ihy ihn =>
    by_cases hx : x i = true <;> simp [negate, eval, hx, ihy, ihn]

@[simp]
lemma depth_negate (t : DT n) : t.negate.depth = t.depth := by
  induction t with
  | leaf b => simp [negate, depth]
  | query i yes no ihy ihn => simp [negate, depth, ihy, ihn]

/-- Conjoin literal `x_i = b` onto term `T`, returning `none` if contradictory. -/
def extendTerm (T : Restriction n) (i : Fin n) (b : Bool) : Option (Restriction n) :=
  match T i with
  | none => some (assign T i b)
  | some b' => if b' = b then some T else none

private lemma evalDNF_filterMap_extendTerm (F : DNF n) (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    evalDNF (F.filterMap fun T => extendTerm T i b) x = (decide (x i = b) && evalDNF F x) := by
  induction F with
  | nil => simp [evalDNF]
  | cons T F ih =>
    have hstep : evalDNF (List.filterMap (fun T => extendTerm T i b) (T :: F)) x =
        ((match extendTerm T i b with | some T' => evalTerm T' x | none => false) ||
          evalDNF (F.filterMap fun T => extendTerm T i b) x) := by
      cases he : extendTerm T i b <;> simp [evalDNF, he]
    rw [hstep, ih]
    change _ = (decide (x i = b) && (evalTerm T x || evalDNF F x))
    rw [Bool.and_or_distrib_left]
    congr 1
    unfold extendTerm
    cases hTi : T i with
    | none =>
      by_cases hx : x i = b
      · simp only [hx, decide_true, Bool.true_and, evalTerm, decide_eq_decide]
        constructor
        · intro h j c hj
          have hji : j ≠ i := fun heq => by subst heq; simp [hTi] at hj
          exact h j c (by simp [assign, Function.update_of_ne hji, hj])
        · intro h j c hj
          by_cases hji : j = i
          · subst hji; simp [assign] at hj; rw [← hj, hx]
          · exact h j c (by simpa [assign, Function.update_of_ne hji] using hj)
      · simp only [hx, decide_false, Bool.false_and, evalTerm, decide_eq_false_iff_not]
        intro hall
        exact hx (hall i b (by simp [assign]))
    | some b' =>
      by_cases hb : b' = b
      · subst hb
        simp only [↓reduceIte]
        by_cases hx : x i = b'
        · simp [hx]
        · have hfalse : evalTerm T x = false := by
            simp only [evalTerm, decide_eq_false_iff_not]
            exact fun hall => hx (hall i b' hTi)
          simp [hx, hfalse]
      · simp only [hb, ↓reduceIte]
        by_cases hx : x i = b
        · have hfalse : evalTerm T x = false := by
            simp only [evalTerm, decide_eq_false_iff_not]
            intro hall
            exact hb ((hall i b' hTi).symm.trans hx)
          simp [hx, hfalse]
        · simp [hx]

private lemma card_support_extendTerm_le {T T' : Restriction n} {i : Fin n} {b : Bool}
    (h : extendTerm T i b = some T') : (support T').card ≤ (support T).card + 1 := by
  unfold extendTerm at h
  cases hTi : T i with
  | none =>
    simp [hTi] at h
    subst h
    have hsub : support (assign T i b) ⊆ insert i (support T) := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        rw [mem_support] at hj ⊢
        simpa [assign, Function.update_of_ne hji] using hj
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  | some b' =>
    by_cases hb : b' = b
    · simp [hTi, hb] at h
      subst h
      exact Nat.le_succ _
    · simp [hTi, hb] at h

/-- Convert a decision tree into an equivalent DNF of width at most `t.depth`. -/
def toDNF : DT n → DNF n
  | .leaf true => [fun _ => none]
  | .leaf false => []
  | .query i yes no =>
      (yes.toDNF.filterMap fun T => extendTerm T i true) ++
      (no.toDNF.filterMap fun T => extendTerm T i false)

lemma evalDNF_toDNF (t : DT n) (x : Fin n → Bool) : evalDNF t.toDNF x = t.eval x := by
  induction t with
  | leaf b => cases b <;> simp [toDNF, evalDNF, evalTerm, eval]
  | query i yes no ihy ihn =>
    rw [toDNF, evalDNF_append, evalDNF_filterMap_extendTerm, evalDNF_filterMap_extendTerm,
      ihy, ihn, eval]
    cases x i <;> simp

lemma hasWidth_toDNF (t : DT n) : HasWidth t.toDNF t.depth := by
  induction t with
  | leaf b =>
    cases b
    · intro T hT; simp [toDNF] at hT
    · intro T hT; simp [toDNF] at hT; subst hT; simp [support, depth]
  | query i yes no ihy ihn =>
    rw [toDNF, depth]
    refine hasWidth_append ?_ ?_
    · intro T' hT'
      rcases List.mem_filterMap.mp hT' with ⟨T, hT, hext⟩
      exact (card_support_extendTerm_le hext).trans
        (Nat.add_le_add_right ((ihy T hT).trans (le_max_left _ _)) 1)
    · intro T' hT'
      rcases List.mem_filterMap.mp hT' with ⟨T, hT, hext⟩
      exact (card_support_extendTerm_le hext).trans
        (Nat.add_le_add_right ((ihn T hT).trans (le_max_right _ _)) 1)

/-- Convert a decision tree into an equivalent CNF of width at most `t.depth`. -/
def toCNF (t : DT n) : CNF n :=
  dualDNF t.negate.toDNF

lemma evalCNF_toCNF (t : DT n) (x : Fin n → Bool) : evalCNF t.toCNF x = t.eval x := by
  rw [toCNF, evalCNF_eq_not_evalDNF_dualDNF]
  have hdd : dualDNF (dualDNF t.negate.toDNF) = t.negate.toDNF := by
    simp [dualDNF, List.map_map, Function.comp_def]
  rw [hdd, evalDNF_toDNF, eval_negate, Bool.not_not]

lemma hasWidth_toCNF (t : DT n) : HasWidth t.toCNF t.depth := by
  rw [toCNF]
  have h := hasWidth_dualDNF (hasWidth_toDNF t.negate)
  rwa [depth_negate] at h

end DT

/-! ### Parity and its lower bound against shallow DNFs and CNFs -/

/-- The parity of `n` Boolean inputs: `true` iff an odd number of inputs equal `true`
(agreeing with `decide (Odd (ACC.weight x))`). -/
def parity (x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i => x i = true).card)

lemma parity_update_not (x : Fin n → Bool) (i : Fin n) :
    parity (Function.update x i (!x i)) = !parity x := by
  set S := Finset.univ.filter fun j : Fin n => x j = true
  set S' := Finset.univ.filter fun j : Fin n => Function.update x i (!x i) j = true
  have hcard : S'.card = S.card + 1 ∨ S.card = S'.card + 1 := by
    cases hx : x i with
    | false =>
      left
      have hnot : i ∉ S := by simp [S, hx]
      have hS' : S' = insert i S := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [S', hx]
        · simp [S', S, hji]
      rw [hS', Finset.card_insert_of_notMem hnot]
    | true =>
      right
      have hmem : i ∈ S := by simp [S, hx]
      have hS' : S' = S.erase i := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [S', hx]
        · simp [S', S, hji]
      rw [hS']
      exact (Finset.card_erase_add_one hmem).symm
  change decide (Odd S'.card) = !decide (Odd S.card)
  rcases hcard with h | h <;> rw [h]
  · by_cases ho : Odd S.card
    · have hne : ¬ Odd (S.card + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
      rw [decide_eq_true ho, decide_eq_false hne]; rfl
    · have hok : Odd (S.card + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
      rw [decide_eq_false ho, decide_eq_true hok]; rfl
  · by_cases ho : Odd S'.card
    · have hne : ¬ Odd (S'.card + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
      rw [decide_eq_true ho, decide_eq_false hne]; rfl
    · have hok : Odd (S'.card + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
      rw [decide_eq_false ho, decide_eq_true hok]; rfl

private lemma parity_apply_update_not (ρ : Restriction n) (x : Fin n → Bool) {i : Fin n}
    (hi : i ∈ freeVars ρ) :
    parity (apply ρ (Function.update x i (!x i))) = !parity (apply ρ x) := by
  have hfree : ρ i = none := mem_freeVars.mp hi
  have hupd : apply ρ (Function.update x i (!x i)) =
      Function.update (apply ρ x) i (!(apply ρ x i)) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [apply, hfree]
    · simp [apply, Function.update_of_ne hji]
  rw [hupd, parity_update_not]

/-- No width-`k` DNF computes parity (or its negation) on a restriction with more than `k` free
variables. -/
theorem not_dnf_parity_xor (F : DNF n) (ρ : Restriction n) (b : Bool) {k : ℕ}
    (hw : HasWidth F k) (hk : k < freeCount ρ) :
    ¬ ∀ x, evalDNF F x = xor b (parity (apply ρ x)) := by
  intro heval
  have hne : (freeVars ρ).Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le k) hk)
  rcases hne with ⟨i₀, hi₀⟩
  let x₀ : Fin n → Bool := fun _ => false
  have htrue : ∃ x, xor b (parity (apply ρ x)) = true := by
    cases h : xor b (parity (apply ρ x₀)) with
    | true => exact ⟨x₀, h⟩
    | false =>
      refine ⟨Function.update x₀ i₀ (!x₀ i₀), ?_⟩
      rw [parity_apply_update_not ρ x₀ hi₀]
      cases b <;> cases hp : parity (apply ρ x₀) <;> simp [hp] at h ⊢
  rcases htrue with ⟨x, hx⟩
  have hdnf : evalDNF F x = true := by rw [heval x, hx]
  simp only [evalDNF, List.any_eq_true] at hdnf
  rcases hdnf with ⟨T, hT, hTeval⟩
  have hcard : (support T).card < (freeVars ρ).card := (hw T hT).trans_lt hk
  have hdiff : (freeVars ρ \ support T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : freeVars ρ ⊆ support T := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact not_lt_of_ge (Finset.card_le_card hsub) hcard
  rcases hdiff with ⟨j, hj⟩
  rcases Finset.mem_sdiff.mp hj with ⟨hj_free, hj_nsupp⟩
  have hTj : T j = none := by
    cases h : T j with
    | none => rfl
    | some c => exfalso; exact hj_nsupp (mem_support.mpr (by simp [h]))
  let x' := Function.update x j (!x j)
  have hT' : evalTerm T x' = true := by
    simp only [evalTerm, decide_eq_true_eq] at hTeval ⊢
    intro i c hTi
    have hij : i ≠ j := fun heq => by subst heq; simp [hTj] at hTi
    simp [x', Function.update_of_ne hij, hTeval i c hTi]
  have hdnf' : evalDNF F x' = true :=
    List.any_eq_true.mpr ⟨T, hT, hT'⟩
  have hp' := parity_apply_update_not ρ x hj_free
  rw [heval x'] at hdnf'
  change xor b (parity (apply ρ (Function.update x j (!x j)))) = true at hdnf'
  rw [hp'] at hdnf'
  cases b <;> cases hp : parity (apply ρ x) <;> simp [hp] at hx hdnf'

/-- No width-`k` DNF computes parity on a restriction with more than `k` free variables. -/
theorem not_dnf_parity (F : DNF n) (ρ : Restriction n) {k : ℕ}
    (hw : HasWidth F k) (hk : k < freeCount ρ) :
    ¬ ∀ x, evalDNF F x = parity (apply ρ x) := by
  simpa using not_dnf_parity_xor F ρ false hw hk

/-- No width-`k` CNF computes parity on a restriction with more than `k` free variables. -/
theorem not_cnf_parity (G : CNF n) (ρ : Restriction n) {k : ℕ}
    (hw : HasWidth G k) (hk : k < freeCount ρ) :
    ¬ ∀ x, evalCNF G x = parity (apply ρ x) := by
  intro heval
  refine not_dnf_parity_xor (dualDNF G) ρ true (hasWidth_dualDNF hw) hk fun x => ?_
  have h := heval x
  rw [evalCNF_eq_not_evalDNF_dualDNF] at h
  cases h1 : evalDNF (dualDNF G) x <;> cases h2 : parity (apply ρ x) <;> simp_all

/-- No decision tree of depth `< freeCount ρ` computes parity under restriction `ρ`. -/
theorem not_dt_parity (dt : DT n) (ρ : Restriction n) (hk : dt.depth < freeCount ρ) :
    ¬ ∀ x, dt.eval x = parity (apply ρ x) := by
  intro heval
  exact not_dnf_parity dt.toDNF ρ (DT.hasWidth_toDNF dt) hk fun x =>
    (DT.evalDNF_toDNF dt x).trans (heval x)

end TruthMines.Core.Complexity.SwitchingLemma
