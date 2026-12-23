module

public import TruthMines.FregeLowerBounds.Quadratic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# A concrete Frege system: the implication–negation Hilbert calculus

To show that the Cook–Reckhow notion `FregeSystem` of `Defs.lean` is inhabited, and to anchor the
quadratic bound at a textbook system, this file formalizes the Hilbert calculus over the basis
`{→, ¬}` with the axiom schemes

* `A → (C → A)`,
* `(A → (C → D)) → ((A → C) → (A → D))`,
* `(¬A → ¬C) → (C → A)`,

and modus ponens, and proves its implicational completeness by Kalmár's argument. The resulting
Frege system is `hilbert`.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-! ## Tree-like derivability -/

/-- Tree-like derivability from hypotheses `Γ` by substitution instances of the rules `R`. -/
inductive Derivable (R : List (Rule B)) (Γ : Set (Formula B)) : Formula B → Prop
  | hyp {A : Formula B} : A ∈ Γ → Derivable R Γ A
  | rule (r : Rule B) (θ : ℕ → Formula B) : r ∈ R →
      (∀ P ∈ r.prems, Derivable R Γ (P.subst θ)) → Derivable R Γ (r.concl.subst θ)

theorem Derivation.append {R : List (Rule B)} {Γ : Set (Formula B)} {π₁ π₂ : List (Formula B)}
    (h₁ : Derivation R Γ π₁) (h₂ : Derivation R Γ π₂) : Derivation R Γ (π₁ ++ π₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | hyp _ hA ih => exact .hyp ih hA
  | rule r θ _ hr hp ih => exact .rule r θ ih hr fun P hP => List.mem_append_left _ (hp P hP)

theorem Derivation.exists_of_forall {R : List (Rule B)} {Γ : Set (Formula B)}
    (l : List (Formula B)) (h : ∀ A ∈ l, ∃ π, Derivation R Γ π ∧ A ∈ π) :
    ∃ π, Derivation R Γ π ∧ ∀ A ∈ l, A ∈ π := by
  induction l with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons A l ih =>
    obtain ⟨π₁, h₁, hA⟩ := h A List.mem_cons_self
    obtain ⟨π₂, h₂, hl⟩ := ih fun C hC => h C (List.mem_cons_of_mem _ hC)
    refine ⟨π₁ ++ π₂, h₁.append h₂, fun C hC => ?_⟩
    rcases List.mem_cons.1 hC with rfl | hC
    · exact List.mem_append_left _ hA
    · exact List.mem_append_right _ (hl C hC)

/-- Tree-like derivations can be written as sequence-like derivations. -/
theorem Derivable.exists_derivation {R : List (Rule B)} {Γ : Set (Formula B)} {A : Formula B}
    (h : Derivable R Γ A) : ∃ π, Derivation R Γ π ∧ A ∈ π := by
  induction h with
  | hyp hA => exact ⟨[_], .hyp .nil hA, List.mem_cons_self⟩
  | rule r θ hr _ ih =>
    obtain ⟨π, hπ, hall⟩ := Derivation.exists_of_forall (r.prems.map fun P => P.subst θ) (by
      intro A hA
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hA
      exact ih P hP)
    exact ⟨_ :: π, .rule r θ hπ hr fun P hP =>
      hall _ (List.mem_map_of_mem (f := fun P => P.subst θ) hP), List.mem_cons_self⟩

/-- Every line of a sequence-like derivation is tree-like derivable. -/
theorem Derivation.derivable {R : List (Rule B)} {Γ : Set (Formula B)} {π : List (Formula B)}
    (h : Derivation R Γ π) : ∀ A ∈ π, Derivable R Γ A := by
  induction h with
  | nil => simp
  | hyp _ hA ih =>
    intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · exact .hyp hA
    · exact ih C hC
  | rule r θ _ hr hp ih =>
    intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · exact .rule r θ hr fun P hP => ih _ (hp P hP)
    · exact ih C hC

/-! ## The basis `{→, ¬}` -/

/-- The connectives of the implication–negation basis. -/
inductive INOp
  | imp
  | neg
  deriving DecidableEq

instance : Fintype INOp := ⟨{.imp, .neg}, fun x => by cases x <;> simp⟩

/-- Arities of `→` and `¬`. -/
def INOp.arity : INOp → ℕ
  | .imp => 2
  | .neg => 1

/-- Truth functions of `→` and `¬`. -/
def INOp.interp : (o : INOp) → (Fin o.arity → Bool) → Bool
  | .imp, f => !(f (0 : Fin 2)) || f (1 : Fin 2)
  | .neg, f => !(f (0 : Fin 1))

/-- The basis `{→, ¬}`. -/
def inBasis : Basis := ⟨INOp, INOp.arity, INOp.interp⟩

/-- Formulas over `{→, ¬}`. -/
abbrev PF : Type := Formula inBasis

/-- Implication. -/
def imp (A C : PF) : PF := .app INOp.imp ![A, C]

/-- Negation. -/
def neg (A : PF) : PF := Formula.un (B := inBasis) INOp.neg A

theorem eval_imp (A C : PF) (v : ℕ → Bool) : (imp A C).eval v = (!(A.eval v) || C.eval v) := rfl

theorem eval_neg (A : PF) (v : ℕ → Bool) : (neg A).eval v = !(A.eval v) := rfl

theorem subst_imp (θ : ℕ → PF) (A C : PF) :
    (imp A C).subst θ = imp (A.subst θ) (C.subst θ) := by
  unfold imp
  simp only [Formula.subst]
  congr 1
  funext (i : Fin 2)
  fin_cases i <;> rfl

theorem subst_neg (θ : ℕ → PF) (A : PF) : (neg A).subst θ = neg (A.subst θ) := rfl

theorem size_imp (A C : PF) : (imp A C).size = A.size + C.size + 1 := by
  change 1 + ∑ i : Fin 2, (![A, C] i).size = _
  simp [Fin.sum_univ_two]
  omega

theorem size_neg (A : PF) : (neg A).size = A.size + 1 := Formula.size_un _ rfl A

/-- Structural induction for formulas over `{→, ¬}`. -/
theorem PF.ind {motive : PF → Prop} (hvar : ∀ n, motive (.var n))
    (himp : ∀ A C, motive A → motive C → motive (imp A C))
    (hneg : ∀ A, motive A → motive (neg A)) (A : PF) : motive A := by
  induction A with
  | var n => exact hvar n
  | app o args ih =>
    cases o with
    | imp =>
      have h : Formula.app (B := inBasis) INOp.imp args =
          imp (args (0 : Fin 2)) (args (1 : Fin 2)) := by
        unfold imp
        congr 1
        funext (i : Fin 2)
        fin_cases i <;> rfl
      rw [h]
      exact himp _ _ (ih (0 : Fin 2)) (ih (1 : Fin 2))
    | neg =>
      have h : Formula.app (B := inBasis) INOp.neg args = neg (args (0 : Fin 1)) := by
        unfold neg Formula.un
        congr 1
        funext (i : Fin 1)
        fin_cases i
        rfl
      rw [h]
      exact hneg _ (ih (0 : Fin 1))

/-! ## The Hilbert calculus -/

/-- Provability from hypotheses `Γ` in the Hilbert calculus over `{→, ¬}`. -/
inductive HProv (Γ : Set PF) : PF → Prop
  | hyp {A : PF} : A ∈ Γ → HProv Γ A
  | axK (A C : PF) : HProv Γ (imp A (imp C A))
  | axS (A C D : PF) : HProv Γ (imp (imp A (imp C D)) (imp (imp A C) (imp A D)))
  | axN (A C : PF) : HProv Γ (imp (imp (neg A) (neg C)) (imp C A))
  | mp {A C : PF} : HProv Γ A → HProv Γ (imp A C) → HProv Γ C

namespace HProv

variable {Γ : Set PF} {A C D : PF}

theorem weaken {Δ : Set PF} (hsub : Γ ⊆ Δ) (h : HProv Γ A) : HProv Δ A := by
  induction h with
  | hyp hA => exact .hyp (hsub hA)
  | axK A C => exact .axK A C
  | axS A C D => exact .axS A C D
  | axN A C => exact .axN A C
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem id (A : PF) : HProv Γ (imp A A) :=
  .mp (.axK A A) (.mp (.axK A (imp A A)) (.axS A (imp A A) A))

/-- The deduction theorem. -/
theorem deduction (h : HProv (insert A Γ) C) : HProv Γ (imp A C) := by
  induction h with
  | hyp hC =>
    rcases Set.mem_insert_iff.1 hC with rfl | hC
    · exact id _
    · exact .mp (.hyp hC) (.axK _ _)
  | axK X Y => exact .mp (.axK X Y) (.axK _ _)
  | axS X Y Z => exact .mp (.axS X Y Z) (.axK _ _)
  | axN X Y => exact .mp (.axN X Y) (.axK _ _)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ (.mp ih₂ (.axS _ _ _))

theorem trans (h₁ : HProv Γ (imp A C)) (h₂ : HProv Γ (imp C D)) : HProv Γ (imp A D) :=
  .mp h₁ (.mp (.mp h₂ (.axK _ A)) (.axS A C D))

theorem contract (h : HProv Γ (imp A (imp A C))) : HProv Γ (imp A C) :=
  .mp (id A) (.mp h (.axS A A C))

theorem efq (A C : PF) : HProv Γ (imp (neg A) (imp A C)) :=
  trans (.axK (neg A) (neg C)) (.axN C A)

theorem dne (A : PF) : HProv Γ (imp (neg (neg A)) A) :=
  contract (trans (efq (neg A) (neg (neg (neg A)))) (.axN A (neg (neg A))))

theorem dni (A : PF) : HProv Γ (imp A (neg (neg A))) :=
  .mp (dne (neg A)) (.axN (neg (neg A)) A)

theorem contra (A C : PF) : HProv Γ (imp (imp A C) (imp (neg C) (neg A))) := by
  apply deduction
  have h : HProv (insert (imp A C) Γ) (imp A C) := .hyp (Set.mem_insert _ _)
  exact .mp (trans (trans (dne A) h) (dni C)) (.axN (neg A) (neg C))

theorem neg_imp (A C : PF) : HProv Γ (imp A (imp (neg C) (neg (imp A C)))) := by
  apply deduction
  have h : HProv (insert A Γ) (imp (imp A C) C) := by
    apply deduction
    exact .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _))
  exact .mp h (contra (imp A C) C)

/-- Proof by cases. -/
theorem cases (A C : PF) : HProv Γ (imp (imp A C) (imp (imp (neg A) C) C)) := by
  apply deduction
  apply deduction
  have h₁ : HProv (insert (imp (neg A) C) (insert (imp A C) Γ)) (imp A C) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h₂ : HProv (insert (imp (neg A) C) (insert (imp A C) Γ)) (imp (neg A) C) :=
    .hyp (Set.mem_insert _ _)
  have h₃ := trans (.mp h₁ (contra A C)) h₂
  have h₄ := HProv.mp h₃ (.mp (efq C (neg (imp C C))) (.axS (neg C) C (neg (imp C C))))
  exact .mp (id C) (.mp h₄ (.axN C (imp C C)))

end HProv

/-! ## Kalmár's completeness argument -/

/-- All variables of the formula have index below `N`. -/
def Formula.VarsLt (N : ℕ) : Formula B → Prop
  | .var n => n < N
  | .app _ args => ∀ i, (args i).VarsLt N

theorem Formula.VarsLt.mono {N M : ℕ} (hNM : N ≤ M) {A : Formula B} (h : A.VarsLt N) :
    A.VarsLt M := by
  induction A with
  | var n => exact lt_of_lt_of_le h hNM
  | app o args ih => exact fun i => ih i (h i)

theorem varsLt_imp {N : ℕ} {A C : PF} : (imp A C).VarsLt N ↔ A.VarsLt N ∧ C.VarsLt N := by
  change (∀ i : Fin 2, (![A, C] i).VarsLt N) ↔ _
  simp [Fin.forall_fin_two]

theorem varsLt_neg {N : ℕ} {A : PF} : (neg A).VarsLt N ↔ A.VarsLt N := by
  change (∀ _ : Fin 1, A.VarsLt N) ↔ _
  exact ⟨fun h => h 0, fun h _ => h⟩

theorem exists_varsLt (A : PF) : ∃ N, A.VarsLt N := by
  induction A using PF.ind with
  | hvar n => exact ⟨n + 1, Nat.lt_succ_self n⟩
  | himp A C ihA ihC =>
    obtain ⟨N, hN⟩ := ihA
    obtain ⟨M, hM⟩ := ihC
    exact ⟨max N M, varsLt_imp.2 ⟨hN.mono (le_max_left _ _), hM.mono (le_max_right _ _)⟩⟩
  | hneg A ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, varsLt_neg.2 hN⟩

/-- The literal on the variable `n` that is true under `v`. -/
def lit (v : ℕ → Bool) (n : ℕ) : PF := if v n then .var n else neg (.var n)

/-- `A` or `¬A`, whichever is true under `v`. -/
def sgn (v : ℕ → Bool) (A : PF) : PF := if A.eval v then A else neg A

/-- The true literals on the variables below `N`. -/
def litsBelow (v : ℕ → Bool) (N : ℕ) : Set PF := {L | ∃ n < N, L = lit v n}

theorem sgn_of_true {v : ℕ → Bool} {A : PF} (h : A.eval v = true) : sgn v A = A := by
  simp [sgn, h]

theorem sgn_of_false {v : ℕ → Bool} {A : PF} (h : A.eval v = false) : sgn v A = neg A := by
  simp [sgn, h]

/-- Kalmár's lemma. -/
theorem kalmar (v : ℕ → Bool) (N : ℕ) (A : PF) (hA : A.VarsLt N) :
    HProv (litsBelow v N) (sgn v A) := by
  induction A using PF.ind with
  | hvar n => exact .hyp ⟨n, hA, rfl⟩
  | himp A C ihA ihC =>
    obtain ⟨hA1, hC1⟩ := varsLt_imp.1 hA
    have ihA := ihA hA1
    have ihC := ihC hC1
    cases hCv : C.eval v with
    | true =>
      rw [sgn_of_true hCv] at ihC
      rw [sgn_of_true (by rw [eval_imp, hCv, Bool.or_true])]
      exact .mp ihC (.axK C A)
    | false =>
      rw [sgn_of_false hCv] at ihC
      cases hAv : A.eval v with
      | true =>
        rw [sgn_of_true hAv] at ihA
        rw [sgn_of_false (by rw [eval_imp, hCv, hAv]; rfl)]
        exact .mp ihC (.mp ihA (HProv.neg_imp A C))
      | false =>
        rw [sgn_of_false hAv] at ihA
        rw [sgn_of_true (by rw [eval_imp, hCv, hAv]; rfl)]
        exact .mp ihA (HProv.efq A C)
  | hneg A ih =>
    have ih := ih (varsLt_neg.1 hA)
    cases hAv : A.eval v with
    | true =>
      rw [sgn_of_true hAv] at ih
      rw [sgn_of_false (by rw [eval_neg, hAv]; rfl)]
      exact .mp ih (HProv.dni A)
    | false =>
      rw [sgn_of_false hAv] at ih
      rw [sgn_of_true (by rw [eval_neg, hAv]; rfl)]
      exact ih

/-- Elimination of the literal hypotheses, one variable at a time. -/
theorem eliminate (A : PF) (N : ℕ) (h : ∀ v, HProv (litsBelow v N) A) : HProv ∅ A := by
  induction N with
  | zero =>
    refine (h fun _ => true).weaken ?_
    rintro L ⟨n, hn, -⟩
    exact absurd hn (Nat.not_lt_zero n)
  | succ N ih =>
    refine ih fun v => ?_
    have key : ∀ b : Bool,
        HProv (insert (lit (Function.update v N b) N) (litsBelow v N)) A := by
      intro b
      refine (h (Function.update v N b)).weaken ?_
      rintro L ⟨n, hn, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | rfl
      · refine Set.mem_insert_of_mem _ ⟨n, hlt, ?_⟩
        simp [lit, Function.update_of_ne (Nat.ne_of_lt hlt)]
      · exact Set.mem_insert _ _
    have h1 : HProv (litsBelow v N) (imp (.var N) A) := by
      have := (key true).deduction
      simpa [lit] using this
    have h0 : HProv (litsBelow v N) (imp (neg (.var N)) A) := by
      have := (key false).deduction
      simpa [lit] using this
    exact .mp h0 (.mp h1 (HProv.cases (.var N) A))

/-- Completeness for tautologies. -/
theorem HProv.of_tautology {A : PF} (hA : A.Tautology) : HProv ∅ A := by
  obtain ⟨N, hN⟩ := exists_varsLt A
  refine eliminate A N fun v => ?_
  have := kalmar v N A hN
  rwa [sgn_of_true (hA v)] at this

theorem eval_foldr_imp (Γ : List PF) (A : PF) (v : ℕ → Bool) :
    (Γ.foldr imp A).eval v = true ↔ ((∀ P ∈ Γ, P.eval v = true) → A.eval v = true) := by
  induction Γ with
  | nil => simp
  | cons P Γ ih =>
    rw [List.foldr_cons, eval_imp, List.forall_mem_cons]
    cases hP : P.eval v <;> simp [ih]

theorem HProv.of_foldr {Δ : Set PF} (Γ : List PF) (A : PF) (h : HProv Δ (Γ.foldr imp A))
    (hΓ : ∀ P ∈ Γ, HProv Δ P) : HProv Δ A := by
  induction Γ with
  | nil => exact h
  | cons P Γ ih =>
    exact ih (.mp (hΓ P List.mem_cons_self) h) fun Q hQ => hΓ Q (List.mem_cons_of_mem _ hQ)

/-- Implicational completeness of the Hilbert calculus. -/
theorem HProv.complete (Γ : List PF) (A : PF) (h : Entails Γ A) : HProv {P | P ∈ Γ} A :=
  HProv.of_foldr Γ A
    ((HProv.of_tautology fun v => (eval_foldr_imp Γ A v).2 (h v)).weaken (Set.empty_subset _))
    fun _ hP => .hyp hP

end TruthMines.FregeLowerBounds
