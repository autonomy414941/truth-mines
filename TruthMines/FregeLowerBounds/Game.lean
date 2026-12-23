module

public import TruthMines.FregeLowerBounds.MethodLimit
public import TruthMines.FregeLowerBounds.Simulation

/-!
# The Prover–Adversary game of Pudlák and Buss

P. Pudlák and S. R. Buss, *How to lie without being (easily) convicted and the lengths of proofs
in propositional calculus*, CSL 1994, LNCS 933, 151–162.

The Adversary claims that a formula `τ` is false. The Prover asks formulas; the Adversary answers
each with a truth value. The Prover wins as soon as the record of answers contains a *simple
contradiction*: a formula answered both ways, or a formula `o(A₁, …, Aₖ)` whose answer disagrees
with the truth table of `o` on the answers to `A₁, …, Aₖ`.

`Forces s d ρ` says that from the record `ρ` the Prover can force a simple contradiction with at
most `d` further queries of formulas of size at most `s`. This file develops the game and its
basic strategies (asking the instances of all subformulas of a rule, descending in a balanced
conjunction). The bridge from Frege proofs is in `GameBound.lean`.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-- A record of the Adversary's answers. -/
abbrev Record (B : Basis) : Type := List (Formula B × Bool)

/-- The record contains a simple contradiction. -/
def Contradictory (ρ : Record B) : Prop :=
  (∃ A : Formula B, (A, true) ∈ ρ ∧ (A, false) ∈ ρ) ∨
    ∃ (o : B.Op) (args : Fin (B.arity o) → Formula B) (b : Fin (B.arity o) → Bool),
      (∀ i, (args i, b i) ∈ ρ) ∧ (Formula.app o args, !B.interp o b) ∈ ρ

theorem Contradictory.mono {ρ ρ' : Record B} (h : Contradictory ρ) (hsub : ρ ⊆ ρ') :
    Contradictory ρ' := by
  rcases h with ⟨A, h1, h0⟩ | ⟨o, args, b, hargs, hnode⟩
  · exact Or.inl ⟨A, hsub h1, hsub h0⟩
  · exact Or.inr ⟨o, args, b, fun i => hsub (hargs i), hsub hnode⟩

theorem label_unique {ρ : Record B} (hρ : ¬ Contradictory ρ) {A : Formula B} {b b' : Bool}
    (h : (A, b) ∈ ρ) (h' : (A, b') ∈ ρ) : b = b' := by
  cases b with
  | true =>
    cases b' with
    | true => rfl
    | false => exact absurd (Or.inl ⟨A, h, h'⟩) hρ
  | false =>
    cases b' with
    | true => exact absurd (Or.inl ⟨A, h', h⟩) hρ
    | false => rfl

/-- `Forces s d ρ`: from the record `ρ` the Prover can force a simple contradiction within `d`
further queries of formulas of size at most `s`. -/
inductive Forces (s : ℕ) : ℕ → Record B → Prop
  | done {d : ℕ} {ρ : Record B} : Contradictory ρ → Forces s d ρ
  | ask {d : ℕ} {ρ : Record B} (A : Formula B) : A.size ≤ s →
      Forces s d ((A, true) :: ρ) → Forces s d ((A, false) :: ρ) → Forces s (d + 1) ρ

theorem Forces.mono_depth {s d d' : ℕ} {ρ : Record B} (h : Forces s d ρ) (hd : d ≤ d') :
    Forces s d' ρ := by
  induction h generalizing d' with
  | done hc => exact .done hc
  | @ask d ρ A hA _ _ ih₁ ih₀ =>
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := ⟨d' - 1, by omega⟩
    exact .ask A hA (ih₁ (by omega)) (ih₀ (by omega))

theorem Forces.mono_record {s d : ℕ} {ρ ρ' : Record B} (h : Forces s d ρ) (hsub : ρ ⊆ ρ') :
    Forces s d ρ' := by
  induction h generalizing ρ' with
  | done hc => exact .done (hc.mono hsub)
  | ask A hA _ _ ih₁ ih₀ =>
    exact .ask A hA (ih₁ (List.cons_subset_cons _ hsub)) (ih₀ (List.cons_subset_cons _ hsub))

theorem Forces.mono_size {s s' d : ℕ} {ρ : Record B} (h : Forces s d ρ) (hs : s ≤ s') :
    Forces s' d ρ := by
  induction h with
  | done hc => exact .done hc
  | ask A hA _ _ ih₁ ih₀ => exact .ask A (le_trans hA hs) ih₁ ih₀

/-- Asking all formulas of a list. -/
theorem Forces.ask_list {s d : ℕ} (l : List (Formula B)) (hs : ∀ A ∈ l, A.size ≤ s)
    (ρ : Record B)
    (h : ∀ ρ' : Record B, ρ ⊆ ρ' → (∀ A ∈ l, ∃ b, (A, b) ∈ ρ') → Forces s d ρ') :
    Forces s (d + l.length) ρ := by
  induction l generalizing ρ with
  | nil => exact h ρ (List.Subset.refl _) (by simp)
  | cons A l ih =>
    rw [List.length_cons, ← add_assoc]
    have step : ∀ b : Bool, Forces s (d + l.length) ((A, b) :: ρ) := by
      intro b
      refine ih (fun C hC => hs C (List.mem_cons_of_mem _ hC)) _ fun ρ' hsub hlab => ?_
      refine h ρ' (fun x hx => hsub (List.mem_cons_of_mem _ hx)) fun C hC => ?_
      rcases List.mem_cons.1 hC with rfl | hC
      · exact ⟨b, hsub List.mem_cons_self⟩
      · exact hlab C hC
    exact .ask A (hs A List.mem_cons_self) (step true) (step false)

/-! ## Subformula occurrences -/

theorem Formula.mem_subs_self (A : Formula B) : A ∈ A.subs := by
  cases A <;> simp [Formula.subs]

theorem Formula.mem_subs_app {o : B.Op} {args : Fin (B.arity o) → Formula B} {C : Formula B} :
    C ∈ (Formula.app o args).subs ↔ C = Formula.app o args ∨ ∃ i, C ∈ (args i).subs := by
  simp [Formula.subs, List.mem_ofFn]

theorem Formula.var_mem_subs {A : Formula B} {n : ℕ} (h : A.HasVar n) : .var n ∈ A.subs := by
  induction A with
  | var m =>
    cases h
    exact Formula.mem_subs_self _
  | app o args ih =>
    obtain ⟨i, hi⟩ := h
    exact Formula.mem_subs_app.2 (Or.inr ⟨i, ih i hi⟩)

theorem Formula.size_subst_le_of_mem_subs (θ : ℕ → Formula B) {P C : Formula B}
    (h : C ∈ P.subs) : (C.subst θ).size ≤ (P.subst θ).size := by
  induction P with
  | var n =>
    rw [Formula.subs, List.mem_singleton] at h
    rw [h]
  | app o args ih =>
    rcases Formula.mem_subs_app.1 h with rfl | ⟨i, hi⟩
    · exact le_rfl
    · calc (C.subst θ).size ≤ ((args i).subst θ).size := ih i hi
        _ ≤ ∑ j, ((args j).subst θ).size :=
          Finset.single_le_sum (f := fun j => ((args j).subst θ).size)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ ((Formula.app o args).subst θ).size := by simp [Formula.subst, Formula.size]

/-! ## Local evaluation -/

/-- In a record without simple contradiction that labels the instances of all subformulas of a
scheme `G`, the label of the instance of `G` is the value of `G` under the labels of the
substituted formulas. -/
theorem eval_mem_of_labelled {ρ : Record B} (hρ : ¬ Contradictory ρ) (θ : ℕ → Formula B)
    (v : ℕ → Bool) (G : Formula B) (hlab : ∀ C ∈ G.subs, ∃ b, (C.subst θ, b) ∈ ρ)
    (hv : ∀ n, G.HasVar n → (θ n, v n) ∈ ρ) : (G.subst θ, G.eval v) ∈ ρ := by
  induction G with
  | var n => exact hv n rfl
  | app o args ih =>
    have hch : ∀ i, ((args i).subst θ, (args i).eval v) ∈ ρ := fun i =>
      ih i (fun C hC => hlab C (Formula.mem_subs_app.2 (Or.inr ⟨i, hC⟩)))
        (fun n hn => hv n ⟨i, hn⟩)
    obtain ⟨b, hb⟩ := hlab _ (Formula.mem_subs_self _)
    by_cases hbe : b = B.interp o fun i => (args i).eval v
    · rw [hbe] at hb
      exact hb
    · refine absurd (Or.inr ⟨o, fun i => (args i).subst θ, fun i => (args i).eval v, hch, ?_⟩) hρ
      have : b = !B.interp o fun i => (args i).eval v := by
        cases b <;> cases h : (B.interp o fun i => (args i).eval v) <;> simp_all
      rw [← this]
      exact hb

open Classical in
/-- The valuation read off from the labels of the substituted formulas. -/
noncomputable def recVal (ρ : Record B) (θ : ℕ → Formula B) : ℕ → Bool :=
  fun n => decide ((θ n, true) ∈ ρ)

theorem mem_recVal {ρ : Record B} {θ : ℕ → Formula B} {n : ℕ} {b : Bool}
    (h : (θ n, b) ∈ ρ) : (θ n, recVal ρ θ n) ∈ ρ := by
  by_cases ht : (θ n, true) ∈ ρ
  · simp [recVal, ht]
  · cases b with
    | true => exact absurd h ht
    | false => simpa [recVal, ht] using h

/-- The instances of all subformulas of the premises and the conclusion of a rule. -/
def Rule.instances (r : Rule B) (θ : ℕ → Formula B) : List (Formula B) :=
  ((r.concl :: r.prems).flatMap Formula.subs).map fun C => C.subst θ

theorem Rule.instances_length (r : Rule B) (θ : ℕ → Formula B) :
    (r.instances θ).length = r.weight := by
  simp only [Rule.instances, List.length_map, List.length_flatMap, Rule.weight]
  congr 1
  exact List.map_congr_left fun X _ => X.subs_length

/-- **A violated sound inference is refuted in a bounded number of queries.** If the premises of
an instance of a sound rule are labelled true and its conclusion false, asking the instances of
all subformulas of the rule produces a simple contradiction. -/
theorem Forces.of_rule {s : ℕ} {r : Rule B} (hr : r.Sound) (θ : ℕ → Formula B) (ρ : Record B)
    (hs : ∀ X ∈ r.concl :: r.prems, (X.subst θ).size ≤ s)
    (hp : ∀ P ∈ r.prems, (P.subst θ, true) ∈ ρ) (hc : (r.concl.subst θ, false) ∈ ρ) :
    Forces s r.weight ρ := by
  have hsz : ∀ A ∈ r.instances θ, A.size ≤ s := by
    intro A hA
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    obtain ⟨X, hX, hCX⟩ := List.mem_flatMap.1 hC
    exact le_trans (Formula.size_subst_le_of_mem_subs θ hCX) (hs X hX)
  have key := Forces.ask_list (d := 0) (r.instances θ) hsz ρ fun ρ' hsub hlab => by
    by_cases hcon : Contradictory ρ'
    · exact .done hcon
    · exfalso
      have hlab' : ∀ X ∈ r.concl :: r.prems, ∀ C ∈ X.subs, ∃ b, (C.subst θ, b) ∈ ρ' :=
        fun X hX C hC => hlab _ (List.mem_map.2 ⟨C, List.mem_flatMap.2 ⟨X, hX, hC⟩, rfl⟩)
      have heval : ∀ X ∈ r.concl :: r.prems, (X.subst θ, X.eval (recVal ρ' θ)) ∈ ρ' := by
        intro X hX
        refine eval_mem_of_labelled hcon θ _ X (hlab' X hX) fun n hn => ?_
        obtain ⟨b, hb⟩ := hlab' X hX _ (Formula.var_mem_subs hn)
        exact mem_recVal hb
      have hprem : ∀ P ∈ r.prems, P.eval (recVal ρ' θ) = true := fun P hP =>
        label_unique hcon (heval P (List.mem_cons_of_mem _ hP)) (hsub (hp P hP))
      have hconcl := hr _ hprem
      have := heval r.concl List.mem_cons_self
      rw [hconcl] at this
      exact hcon (Or.inl ⟨_, this, hsub hc⟩)
  simpa [Rule.instances_length] using key

end TruthMines.FregeLowerBounds
