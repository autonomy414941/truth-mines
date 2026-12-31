module
public import TruthMines.Results.JointParityBarrier.Statement.Overlap

/-! # Testing all logical parity sectors of a fixed code

A grading records the two types of marked Pauli words acting on a common
space. Each test has its own expansion, with no restriction on how the
logical label determines its coefficients or locations. For the code
application the reference operators P,Q act on the logical half of a
maximally entangled state. The physical tests are tensored with identity
on this reference. The sector condition only tests the promised relation
between the projections and the logical operators on one common vector. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ I : Type} [DecidableEq σ] [Fintype σ] [Fintype I]
local notation "EndE" => E →L[ℂ] E

structure Grading (E σ : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq σ] [Fintype σ] where
  word : Bool → Finset σ → (E →L[ℂ] E) → Prop
  unit : ∀ side, word side ∅ 1
  scale : ∀ {side S A} (a : ℝ), word side S A → word side S (a • A)
  product : ∀ {side S T A B}, word side S A → word side T B →
    word side (symmDiff S T) (A * B)
  swap : ∀ {S T A B}, word false S A → word true T B →
    A * B = phase S T • (B * A)

structure Terms (n : ℕ) (E I σ : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  op : I → Label n → E →L[ℂ] E
  mark : I → Label n → Finset σ

def Terms.value (D : Terms n E I σ) (s : Label n) : EndE := ∑ i, D.op i s

structure Terms.Bounded (D : Terms n E I σ) (G : Grading E σ) (side : Bool)
    (k : ℕ) (c : ℝ) : Prop where
  words : ∀ i s, G.word side (D.mark i s) (D.op i s)
  size : ∀ i s, (D.mark i s).card ≤ k
  cost : ∀ s, ∑ i, ‖D.op i s‖ ≤ c

def expands (G : Grading E σ) (side : Bool) (H : Label n → E →L[ℂ] E) (k : ℕ) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (D : Terms n E I σ), D.Bounded G side k c ∧ D.value = H

def reflection (P : EndE) : Prop := star P = P ∧ P * P = 1

structure Logical (P Q A B : Label n → E →L[ℂ] E) : Prop where
  first : ∀ s, reflection (P s)
  second : ∀ t, reflection (Q t)
  signs : ∀ s t, Q t * P s = bit s t • (P s * Q t)
  pa : ∀ s t, Commute (P s) (A t)
  pb : ∀ s t, Commute (P s) (B t)
  qa : ∀ s t, Commute (Q s) (A t)
  qb : ∀ s t, Commute (Q s) (B t)

/-- Zero energy on the tested sector, a full lower bound on its complement. -/
structure Selects (u : E) (P H F : EndE) (b : ℝ) : Prop where
  self : star H = H
  norm : ∀ x, ray H x ≤ ‖x‖^2
  proj : projection F
  zero : H * F = 0
  gap : ∀ x, F x = 0 → b * ‖x‖^2 ≤ ray H x
  match_state : (2:ℝ) • F u = u + P u

end
end TruthMines.Results.JointParityBarrier
