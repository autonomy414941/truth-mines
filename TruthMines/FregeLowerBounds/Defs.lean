module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Basic

/-!
# Frege proof systems (Cook–Reckhow) and proof size

Faithful definitions of propositional Frege systems over an arbitrary finite basis of Boolean
connectives, following

* S. A. Cook and R. A. Reckhow, *The relative efficiency of propositional proof systems*,
  J. Symbolic Logic 44 (1979), 36–50, §2;
* J. Krajíček, *Bounded Arithmetic, Propositional Logic and Complexity Theory*, CUP 1995, §4.4.

A *Frege rule* is a pair `(C₁, …, Cₖ) / D` of formulas with `C₁, …, Cₖ ⊨ D`; an inference is a
substitution instance of a rule. A *Frege system* is a finite set of Frege rules that is
implicationally complete. A proof is a finite sequence of formulas, each inferred from earlier
ones; its *size* is the total number of symbol occurrences and its *length* the number of lines.

The file also states the open problem this package is aimed at
(`FregeSystem.PolynomiallyBounded`, `SuperpolynomialFregeLowerBound`); nothing here resolves it.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

/-- A propositional basis: a type of connectives with arities and Boolean truth functions. -/
structure Basis where
  /-- The connectives. -/
  Op : Type
  /-- The arity of a connective (`0` for propositional constants). -/
  arity : Op → ℕ
  /-- The truth function of a connective. -/
  interp : (o : Op) → (Fin (arity o) → Bool) → Bool

variable {B : Basis}

/-- Propositional formulas over the basis `B` with variables indexed by `ℕ`. -/
inductive Formula (B : Basis) : Type
  | var : ℕ → Formula B
  | app : (o : B.Op) → (Fin (B.arity o) → Formula B) → Formula B

namespace Formula

/-- Symbol size: the number of occurrences of variables and connectives. -/
def size : Formula B → ℕ
  | var _ => 1
  | app _ args => 1 + ∑ i, (args i).size

/-- Truth value under an assignment. -/
def eval (v : ℕ → Bool) : Formula B → Bool
  | var n => v n
  | app o args => B.interp o fun i => (args i).eval v

/-- Simultaneous substitution of formulas for variables. -/
def subst (θ : ℕ → Formula B) : Formula B → Formula B
  | var n => θ n
  | app o args => app o fun i => (args i).subst θ

/-- A tautology is a formula true under every assignment. -/
def Tautology (A : Formula B) : Prop := ∀ v, A.eval v = true

/-- The list of occurrences of non-variable subformulas. -/
def nvSub : Formula B → List (Formula B)
  | var _ => []
  | app o args => app o args :: (List.ofFn fun i => (args i).nvSub).flatten

theorem size_pos (A : Formula B) : 0 < A.size := by
  cases A <;> simp [size]

theorem eval_subst (v : ℕ → Bool) (θ : ℕ → Formula B) (A : Formula B) :
    (A.subst θ).eval v = A.eval fun n => (θ n).eval v := by
  induction A with
  | var n => rfl
  | app o args ih => simp only [subst, eval, ih]

theorem subst_subst (θ θ' : ℕ → Formula B) (A : Formula B) :
    (A.subst θ).subst θ' = A.subst fun n => (θ n).subst θ' := by
  induction A with
  | var n => rfl
  | app o args ih => simp only [subst, ih]

theorem Tautology.subst {A : Formula B} (h : A.Tautology) (θ : ℕ → Formula B) :
    (A.subst θ).Tautology := fun v => by
  rw [eval_subst]; exact h _

theorem mem_nvSub_app {o : B.Op} {args : Fin (B.arity o) → Formula B} {C : Formula B} :
    C ∈ (app o args).nvSub ↔ C = app o args ∨ ∃ i, C ∈ (args i).nvSub := by
  simp [nvSub, List.mem_ofFn]

theorem nvSub_length_le (A : Formula B) : A.nvSub.length ≤ A.size := by
  induction A with
  | var n => simp [nvSub]
  | app o args ih =>
    simp only [nvSub, size, List.length_cons, List.length_flatten, List.map_ofFn]
    rw [List.sum_ofFn, add_comm]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) 1

/-- An instance of a non-variable subformula of `P` is no larger than the instance of `P`. -/
theorem size_subst_le_of_mem_nvSub (θ : ℕ → Formula B) {P C : Formula B} (h : C ∈ P.nvSub) :
    (C.subst θ).size ≤ (P.subst θ).size := by
  induction P with
  | var n => simp [nvSub] at h
  | app o args ih =>
    rcases mem_nvSub_app.1 h with rfl | ⟨i, hi⟩
    · exact le_rfl
    · calc (C.subst θ).size ≤ ((args i).subst θ).size := ih i hi
        _ ≤ ∑ j, ((args j).subst θ).size :=
          Finset.single_le_sum (f := fun j => ((args j).subst θ).size)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ ((app o args).subst θ).size := by simp [subst, size]

/-- Two substitutions producing the same instance of `P` agree on all subformulas of `P`. -/
theorem subst_eq_of_mem_nvSub {θ θ' : ℕ → Formula B} {P : Formula B}
    (h : P.subst θ = P.subst θ') {C : Formula B} (hC : C ∈ P.nvSub) :
    C.subst θ = C.subst θ' := by
  induction P with
  | var n => simp [nvSub] at hC
  | app o args ih =>
    rcases mem_nvSub_app.1 hC with rfl | ⟨i, hi⟩
    · exact h
    · simp only [subst, app.injEq, heq_eq_eq, true_and] at h
      exact ih i (congrFun h i) hi

end Formula

/-- A Frege rule `(C₁, …, Cₖ) / D`. Axiom schemes are rules without premises. -/
structure Rule (B : Basis) where
  /-- The premises `C₁, …, Cₖ`. -/
  prems : List (Formula B)
  /-- The conclusion `D`. -/
  concl : Formula B

/-- Semantic entailment `Γ ⊨ A`. -/
def Entails (Γ : List (Formula B)) (A : Formula B) : Prop :=
  ∀ v, (∀ P ∈ Γ, P.eval v = true) → A.eval v = true

/-- A rule is sound when its premises entail its conclusion. -/
def Rule.Sound (r : Rule B) : Prop := Entails r.prems r.concl

/-- `Derivation R Γ π`: the list `π` (most recent line first) is a derivation from the hypotheses
`Γ` in which every other line follows from earlier lines by a substitution instance of a rule
in `R`. -/
inductive Derivation (R : List (Rule B)) (Γ : Set (Formula B)) : List (Formula B) → Prop
  | nil : Derivation R Γ []
  | hyp {π : List (Formula B)} {A : Formula B} :
      Derivation R Γ π → A ∈ Γ → Derivation R Γ (A :: π)
  | rule {π : List (Formula B)} (r : Rule B) (θ : ℕ → Formula B) :
      Derivation R Γ π → r ∈ R → (∀ P ∈ r.prems, P.subst θ ∈ π) →
      Derivation R Γ (r.concl.subst θ :: π)

/-- The size of a proof: the total number of symbol occurrences in its lines. -/
def proofSize (π : List (Formula B)) : ℕ := (π.map Formula.size).sum

/-- A basis is complete (adequate) if every Boolean function is computed by a formula. -/
def Basis.Complete (B : Basis) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), ∃ A : Formula B, ∀ v : ℕ → Bool,
    A.eval v = f fun i => v i

/-- A Frege system over the basis `B` (Cook–Reckhow): a finite list of sound rules that is
implicationally complete. -/
structure FregeSystem (B : Basis) where
  /-- The finitely many rules of the system. -/
  rules : List (Rule B)
  /-- Every rule is sound. -/
  sound : ∀ r ∈ rules, r.Sound
  /-- Implicational completeness: semantic consequences are derivable. -/
  complete : ∀ (Γ : List (Formula B)) (A : Formula B), Entails Γ A →
    ∃ π, Derivation rules {P | P ∈ Γ} π ∧ A ∈ π

namespace FregeSystem

/-- `π` is an `F`-proof of `τ`: a derivation without hypotheses containing the line `τ`. -/
def Proves (F : FregeSystem B) (π : List (Formula B)) (τ : Formula B) : Prop :=
  Derivation F.rules ∅ π ∧ τ ∈ π

/-- `F` is polynomially bounded: some fixed polynomial bounds the size of the shortest `F`-proof of
every tautology in terms of the size of the tautology. -/
def PolynomiallyBounded (F : FregeSystem B) : Prop :=
  ∃ k : ℕ, ∀ τ : Formula B, τ.Tautology →
    ∃ π, F.Proves π τ ∧ proofSize π ≤ τ.size ^ k + k

end FregeSystem

/-- **The open problem** (Cook–Reckhow 1979): no Frege system over a finite complete basis is
polynomially bounded. By Reckhow's theorem this is equivalent to the same statement for any single
Frege system. This is a statement only; it is not proved in this package. -/
def SuperpolynomialFregeLowerBound : Prop :=
  ∀ (B : Basis), Finite B.Op → B.Complete → ∀ F : FregeSystem B, ¬ F.PolynomiallyBounded

end TruthMines.FregeLowerBounds
