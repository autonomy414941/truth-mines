module

public import TruthMines.FregeLowerBounds.Hilbert

/-!
# The Hilbert calculus as a Frege system, and its quadratic lower bound

The Hilbert calculus over `{→, ¬}` of `Hilbert.lean`, presented by four Frege rules, is a Frege
system in the sense of Cook–Reckhow (`hilbert`), the basis `{→, ¬}` is finite and complete, and
every `hilbert`-proof of the tower `¬²ⁿ (p₀ → p₀)` (a tautology of size `2n + 3`) has at least
`n² / 16` symbols and at least `(2n + 1) / 32` lines (`hilbert_quadratic_lower_bound`).
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

/-- The scheme `A → (C → A)`. -/
def ruleK : Rule inBasis := ⟨[], imp (.var 0) (imp (.var 1) (.var 0))⟩

/-- The scheme `(A → (C → D)) → ((A → C) → (A → D))`. -/
def ruleS : Rule inBasis :=
  ⟨[], imp (imp (.var 0) (imp (.var 1) (.var 2)))
    (imp (imp (.var 0) (.var 1)) (imp (.var 0) (.var 2)))⟩

/-- The scheme `(¬A → ¬C) → (C → A)`. -/
def ruleN : Rule inBasis := ⟨[], imp (imp (neg (.var 0)) (neg (.var 1))) (imp (.var 1) (.var 0))⟩

/-- Modus ponens. -/
def ruleMP : Rule inBasis := ⟨[.var 0, imp (.var 0) (.var 1)], .var 1⟩

/-- The rules of the Hilbert calculus. -/
def hilbertRules : List (Rule inBasis) := [ruleK, ruleS, ruleN, ruleMP]

/-- The substitution `p₀ ↦ A, p₁ ↦ C, pₙ ↦ D` for `n ≥ 2`. -/
def sub3 (A C D : PF) : ℕ → PF
  | 0 => A
  | 1 => C
  | _ => D

theorem HProv.derivable {Γ : Set PF} {A : PF} (h : HProv Γ A) : Derivable hilbertRules Γ A := by
  induction h with
  | hyp hA => exact .hyp hA
  | axK A C =>
    have := Derivable.rule (R := hilbertRules) (Γ := Γ) ruleK (sub3 A C A) (by simp [hilbertRules]) (by simp [ruleK])
    simpa [ruleK, subst_imp, Formula.subst, sub3] using this
  | axS A C D =>
    have := Derivable.rule (R := hilbertRules) (Γ := Γ) ruleS (sub3 A C D) (by simp [hilbertRules]) (by simp [ruleS])
    simpa [ruleS, subst_imp, Formula.subst, sub3] using this
  | axN A C =>
    have := Derivable.rule (R := hilbertRules) (Γ := Γ) ruleN (sub3 A C A) (by simp [hilbertRules]) (by simp [ruleN])
    simpa [ruleN, subst_imp, subst_neg, Formula.subst, sub3] using this
  | @mp A C _ _ ih₁ ih₂ =>
    have := Derivable.rule (R := hilbertRules) (Γ := Γ) ruleMP (sub3 A C C) (by simp [hilbertRules]) (by
      intro P hP
      simp only [ruleMP, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · simpa [Formula.subst, sub3] using ih₁
      · simpa [subst_imp, Formula.subst, sub3] using ih₂)
    simpa [ruleMP, Formula.subst, sub3] using this

theorem hilbertRules_sound : ∀ r ∈ hilbertRules, r.Sound := by
  intro r hr v hv
  simp only [hilbertRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [ruleK, eval_imp, Formula.eval]
    cases v 0 <;> cases v 1 <;> rfl
  · simp only [ruleS, eval_imp, Formula.eval]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · simp only [ruleN, eval_imp, eval_neg, Formula.eval]
    cases v 0 <;> cases v 1 <;> rfl
  · have h0 := hv (.var 0) (by simp [ruleMP])
    have h1 := hv (imp (.var 0) (.var 1)) (by simp [ruleMP])
    simp only [eval_imp, Formula.eval] at h0 h1
    simp only [ruleMP, Formula.eval]
    rw [h0] at h1
    simpa using h1

/-- **The Hilbert calculus over `{→, ¬}` is a Frege system.** -/
def hilbert : FregeSystem inBasis where
  rules := hilbertRules
  sound := hilbertRules_sound
  complete Γ A h := (HProv.complete Γ A h).derivable.exists_derivation

theorem ruleWeight_hilbertRules : ruleWeight hilbertRules = 32 := by
  simp [ruleWeight, hilbertRules, Rule.weight, ruleK, ruleS, ruleN, ruleMP, size_imp, size_neg,
    Formula.size]

/-- The identity tautology `p₀ → p₀`. -/
def idTaut : PF := imp (.var 0) (.var 0)

theorem idTaut_tautology : idTaut.Tautology := fun v => by
  simp only [idTaut, eval_imp, Formula.eval]
  cases v 0 <;> rfl

/-- **Quadratic lower bound for the Hilbert calculus.** The tower `¬²ⁿ (p₀ → p₀)` is a tautology
of size `2n + 3`, and each of its proofs `π` in the Hilbert calculus satisfies
`2n + 1 ≤ 32 · (number of lines)` and `2n² ≤ 32 · (number of symbols)`. -/
theorem hilbert_quadratic_lower_bound (n : ℕ) :
    (tower (B := inBasis) INOp.neg idTaut (2 * n)).Tautology ∧
      (tower (B := inBasis) INOp.neg idTaut (2 * n)).size = 2 * n + 3 ∧
      ∀ π, hilbert.Proves π (tower (B := inBasis) INOp.neg idTaut (2 * n)) →
        2 * n + 1 ≤ 32 * π.length ∧ 2 * n ^ 2 ≤ 32 * proofSize π := by
  have h := hilbert.quadratic_lower_bound INOp.neg rfl (fun b => rfl) idTaut idTaut_tautology n
  have hw : ruleWeight hilbert.rules = 32 := ruleWeight_hilbertRules
  rw [hw] at h
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]
  simp [idTaut, size_imp, Formula.size]
  omega

/-! ## The basis `{→, ¬}` is finite and complete -/

theorem inBasis_finite : Finite inBasis.Op := inferInstanceAs (Finite INOp)

/-- The formula `if pₙ then A else C`, written `¬((pₙ → A) → ¬(¬pₙ → C))`. -/
def iteVar (n : ℕ) (A C : PF) : PF :=
  neg (imp (imp (.var n) A) (neg (imp (neg (.var n)) C)))

theorem eval_iteVar (n : ℕ) (A C : PF) (v : ℕ → Bool) :
    (iteVar n A C).eval v = if v n then A.eval v else C.eval v := by
  simp only [iteVar, eval_neg, eval_imp, Formula.eval]
  cases v n <;> cases A.eval v <;> cases C.eval v <;> rfl

/-- The basis `{→, ¬}` is complete: every Boolean function is computed by a formula. -/
theorem inBasis_complete : inBasis.Complete := by
  intro n
  induction n with
  | zero =>
    intro f
    cases hf : f (fun i => i.elim0) with
    | true =>
      refine ⟨idTaut, fun v => ?_⟩
      rw [idTaut_tautology v, ← hf]
      congr 1
      funext i
      exact i.elim0
    | false =>
      refine ⟨neg idTaut, fun v => ?_⟩
      have hv : (neg idTaut).eval v = false := by rw [eval_neg, idTaut_tautology v]; rfl
      rw [hv, ← hf]
      congr 1
      funext i
      exact i.elim0
  | succ n ih =>
    intro f
    obtain ⟨A₁, h₁⟩ := ih fun g => f (Fin.snoc g true)
    obtain ⟨A₀, h₀⟩ := ih fun g => f (Fin.snoc g false)
    refine ⟨iteVar n A₁ A₀, fun v => ?_⟩
    have hsnoc : (fun i : Fin (n + 1) => v i) =
        Fin.snoc (α := fun _ => Bool) (fun i : Fin n => v i) (v n) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [eval_iteVar, hsnoc, h₁, h₀]
    cases v n <;> rfl

end TruthMines.FregeLowerBounds
