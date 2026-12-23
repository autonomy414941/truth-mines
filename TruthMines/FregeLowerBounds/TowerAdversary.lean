module

public import TruthMines.FregeLowerBounds.GameProof
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A worked Adversary: the binary-search strategy for negation towers

For the tower `τₙ = ¬²ⁿ T` the Adversary can survive `log₂ (2n)` rounds of the Pudlák–Buss game
against queries of *any* size (`not_forces_tower`). The Adversary keeps a set of candidate
positions `c ∈ [1, 2n]`; for each candidate, `flipEval v (¬ᶜ T)` is a labelling of all formulas
that is truth-functional everywhere except at the single formula `¬ᶜ T`, and labels `τₙ` false.
A record consistent with two candidates has no simple contradiction, and each answer keeps at
least half of the candidates.

This is the game-theoretic form of the linear lower bound on the number of proof lines, and it
shows where the known technique stops: the Adversary hides one defect among linearly many
positions, which is worth only `log n` rounds. The open problem asks for `ω(log n)` rounds
against polynomial-size queries.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

open Classical in
/-- The labelling that evaluates formulas under `v` truth-functionally, except that the label of
the single formula `σ` is the negation of what its truth table prescribes. -/
noncomputable def flipEval (v : ℕ → Bool) (σ : Formula B) : Formula B → Bool
  | .var n => if Formula.var n = σ then !v n else v n
  | .app o args =>
    if Formula.app o args = σ then !B.interp o fun i => flipEval v σ (args i)
    else B.interp o fun i => flipEval v σ (args i)

theorem flipEval_app_of_ne {v : ℕ → Bool} {σ : Formula B} {o : B.Op}
    {args : Fin (B.arity o) → Formula B} (h : Formula.app o args ≠ σ) :
    flipEval v σ (.app o args) = B.interp o fun i => flipEval v σ (args i) := by
  simp [flipEval, h]

theorem flipEval_app_self (v : ℕ → Bool) (o : B.Op) (args : Fin (B.arity o) → Formula B) :
    flipEval v (.app o args) (.app o args) =
      !B.interp o fun i => flipEval v (.app o args) (args i) := by
  simp [flipEval]

theorem flipEval_eq_eval_of_not_mem_subs {v : ℕ → Bool} {σ A : Formula B} (h : σ ∉ A.subs) :
    flipEval v σ A = A.eval v := by
  induction A with
  | var n =>
    have hne : Formula.var n ≠ σ := fun h' => h (by rw [← h']; exact Formula.mem_subs_self _)
    simp [flipEval, hne, Formula.eval]
  | app o args ih =>
    have hne : Formula.app o args ≠ σ := fun h' => h (by rw [← h']; exact Formula.mem_subs_self _)
    rw [flipEval_app_of_ne hne]
    simp only [Formula.eval]
    congr 1
    funext i
    exact ih i fun hi => h (Formula.mem_subs_app.2 (Or.inr ⟨i, hi⟩))

/-- A record consistent with the flipped labellings of two different formulas contains no simple
contradiction: the only defect of each labelling is at its own flipped formula. -/
theorem not_contradictory_of_two {v : ℕ → Bool} {σ σ' : Formula B} (hne : σ ≠ σ')
    {ρ : Record B} (hρ : ∀ x ∈ ρ, flipEval v σ x.1 = x.2)
    (hρ' : ∀ x ∈ ρ, flipEval v σ' x.1 = x.2) : ¬ Contradictory ρ := by
  rintro (⟨A, h1, h0⟩ | ⟨o, args, b, hargs, hnode⟩)
  · have e1 : flipEval v σ A = true := hρ _ h1
    have e0 : flipEval v σ A = false := hρ _ h0
    rw [e1] at e0
    exact Bool.noConfusion e0
  · have key : ∀ σ₀ : Formula B, (∀ x ∈ ρ, flipEval v σ₀ x.1 = x.2) →
        Formula.app o args = σ₀ := by
      intro σ₀ h₀
      by_contra hne₀
      have hnode' : flipEval v σ₀ (.app o args) = !B.interp o b := h₀ _ hnode
      rw [flipEval_app_of_ne hne₀] at hnode'
      have hb : (fun i => flipEval v σ₀ (args i)) = b := funext fun i => h₀ _ (hargs i)
      rw [hb] at hnode'
      cases hi : B.interp o b <;> rw [hi] at hnode' <;> exact Bool.noConfusion hnode'
    exact hne ((key σ hρ).symm.trans (key σ' hρ'))

theorem tower_not_mem_subs (o : B.Op) (h1 : B.arity o = 1) (T : Formula B) {j c : ℕ}
    (hjc : j < c) : tower o T c ∉ (tower o T j).subs := by
  intro h
  have := Formula.size_le_of_mem_subs h
  rw [size_tower o h1, size_tower o h1] at this
  omega

/-- Above the flipped position every label of the tower is the negation of the true value. -/
theorem flipEval_tower (o : B.Op) (h1 : B.arity o = 1)
    (hneg : ∀ b : Bool, B.interp o (fun _ => b) = !b) (T : Formula B) (v : ℕ → Bool) {c : ℕ}
    (hc : 1 ≤ c) (d : ℕ) :
    flipEval v (tower o T c) (tower o T (c + d)) = !((not)^[c + d] (T.eval v)) := by
  induction d with
  | zero =>
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hform : tower o T (c' + 1) = Formula.app o fun _ => tower o T c' := tower_succ o T c'
    rw [Nat.add_zero, hform, flipEval_app_self, hneg, Bool.not_not, ← hform,
      flipEval_eq_eval_of_not_mem_subs (tower_not_mem_subs o h1 T (Nat.lt_succ_self c')),
      eval_tower o hneg, Function.iterate_succ_apply', Bool.not_not]
  | succ d ih =>
    have hform : tower o T (c + (d + 1)) = Formula.app o fun _ => tower o T (c + d) :=
      tower_succ o T (c + d)
    have hne : (Formula.app o fun _ => tower o T (c + d)) ≠ tower o T c := by
      rw [← hform]
      intro h
      have := tower_injective o h1 T h
      omega
    rw [hform, flipEval_app_of_ne hne, hneg, ih, ← add_assoc, Function.iterate_succ_apply']

open Classical in
/-- The candidate positions still consistent with the record. -/
noncomputable def towerCands (o : B.Op) (T : Formula B) (v : ℕ → Bool) (n : ℕ)
    (ρ : Record B) : Finset ℕ :=
  (Finset.Icc 1 (2 * n)).filter fun c => ∀ x ∈ ρ, flipEval v (tower o T c) x.1 = x.2

/-- Each query at most halves the set of candidates, and the Prover has not won while two
candidates remain. -/
theorem towerCands_card_le (o : B.Op) (h1 : B.arity o = 1) (T : Formula B) (v : ℕ → Bool)
    (n : ℕ) {s d : ℕ} {ρ : Record B} (h : Forces s d ρ) :
    (towerCands o T v n ρ).card ≤ 2 ^ d := by
  induction h with
  | done hc =>
    refine le_trans (Finset.card_le_one.2 fun c hc₁ c' hc₂ => ?_) Nat.one_le_two_pow
    by_contra hne
    simp only [towerCands, Finset.mem_filter] at hc₁ hc₂
    exact not_contradictory_of_two (fun h => hne (tower_injective o h1 T h)) hc₁.2 hc₂.2 hc
  | @ask d ρ A hA _ _ ih₁ ih₀ =>
    have hsub : towerCands o T v n ρ ⊆
        towerCands o T v n ((A, true) :: ρ) ∪ towerCands o T v n ((A, false) :: ρ) := by
      intro c hc
      simp only [towerCands, Finset.mem_filter, Finset.mem_union, List.forall_mem_cons] at hc ⊢
      cases hv : flipEval v (tower o T c) A
      · exact Or.inr ⟨hc.1, rfl, hc.2⟩
      · exact Or.inl ⟨hc.1, rfl, hc.2⟩
    calc (towerCands o T v n ρ).card
        ≤ (towerCands o T v n ((A, true) :: ρ) ∪ towerCands o T v n ((A, false) :: ρ)).card :=
          Finset.card_le_card hsub
      _ ≤ (towerCands o T v n ((A, true) :: ρ)).card +
          (towerCands o T v n ((A, false) :: ρ)).card := Finset.card_union_le _ _
      _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add ih₁ ih₀
      _ = 2 ^ (d + 1) := by ring

/-- **The binary-search Adversary.** For the tower `¬²ⁿ T` over a tautology `T`, the Prover
cannot convict the Adversary within `d` queries when `2 ^ d < 2n`, whatever the size of the
queries. -/
theorem not_forces_tower (o : B.Op) (h1 : B.arity o = 1)
    (hneg : ∀ b : Bool, B.interp o (fun _ => b) = !b) (T : Formula B) (hT : T.Tautology)
    (n s d : ℕ) (hd : 2 ^ d < 2 * n) : ¬ Forces s d [(tower o T (2 * n), false)] := by
  intro h
  have hcard := towerCands_card_le o h1 T (fun _ => true) n h
  have hall : towerCands o T (fun _ => true) n [(tower o T (2 * n), false)] =
      Finset.Icc 1 (2 * n) := by
    refine Finset.filter_true_of_mem fun c hc x hx => ?_
    rw [List.mem_singleton] at hx
    subst hx
    obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.1 hc
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hc2
    change flipEval _ (tower o T c) (tower o T (2 * n)) = false
    rw [hd', flipEval_tower o h1 hneg T _ hc1 d', ← hd', ← eval_tower o hneg,
      tautology_tower_even o hneg hT n]
    rfl
  rw [hall, Nat.card_Icc] at hcard
  omega

/-- The Adversary bound turned into a proof-length bound through `forces_of_proves`: every proof
of the tower in a Frege system over a basis with negation and a conjunction gadget has a number
of lines `m` with `2n ≤ 2 ^ (1 + K (|G| + 3) + W + W K (|G| + 2))`, `K = ⌈log₂ m⌉`. This is weaker
than the linear bound of `FregeSystem.quadratic_lower_bound`; it is recorded as an end-to-end use
of the adversary method. -/
theorem FregeSystem.tower_lines_of_adversary (F : FregeSystem B) (g : ConjGadget B) (o : B.Op)
    (h1 : B.arity o = 1) (hneg : ∀ b : Bool, B.interp o (fun _ => b) = !b) (T : Formula B)
    (hT : T.Tautology) (n : ℕ) {π : List (Formula B)} (hπ : F.Proves π (tower o T (2 * n))) :
    2 * n ≤ 2 ^ (1 + Nat.clog 2 π.length * (g.G.size + 3) +
      (ruleWeight F.rules + ruleWeight F.rules * (Nat.clog 2 π.length * (g.G.size + 2)))) := by
  by_contra hlt
  exact not_forces_tower o h1 hneg T hT n _ _ (Nat.lt_of_not_le hlt) (F.forces_of_proves g hπ)

end TruthMines.FregeLowerBounds
