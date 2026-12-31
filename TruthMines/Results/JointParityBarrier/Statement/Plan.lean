module
public import TruthMines.Core.Complexity.Threshold.DepthTwo
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Two labelled families of operators on the same space.
A product can be a joint test involving both labels. The intersection of
two finite sets gives the sign for switching their order. The bound on
the cardinalities is independent of the number of sites. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

open TruthMines.Core.Complexity.Threshold

abbrev Label (n : ℕ) := Fin n → Bool

def bit {n : ℕ} (s t : Label n) : ℝ := (ipSign s t : ℝ)

def phase {σ : Type} [Fintype σ] [DecidableEq σ] (S T : Finset σ) : ℝ :=
  ∏ i, if i ∈ S ∧ i ∈ T then -1 else 1

structure Plan (n : ℕ) (E I σ : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  L : I → Label n → E →L[ℂ] E
  R : I → Label n → E →L[ℂ] E
  left : I → Label n → Finset σ
  right : I → Label n → Finset σ

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq σ]
local notation "EndE" => E →L[ℂ] E


def Plan.eval (D : Plan n E I σ) (s t : Label n) : EndE :=
  ∑ i, D.L i s * D.R i t

structure Plan.Valid (D : Plan n E I σ) (k : ℕ) (c : ℝ) : Prop where
  lsize : ∀ i s, (D.left i s).card ≤ k
  rsize : ∀ i t, (D.right i t).card ≤ k
  swap : ∀ i j s t, D.R i t * D.L j s =
    phase (D.left j s) (D.right i t) • (D.L j s * D.R i t)
  row : ∀ s (x : E), ∑ i, ‖(star (D.L i s)) x‖^2 ≤ c * ‖x‖^2
  col : ∀ t (y : E), ∑ i, ‖D.R i t y‖^2 ≤ c * ‖y‖^2

/-- Factorization with bounded sign supports and row and column norms. -/
def presented (H : Label n → Label n → E →L[ℂ] E) (k : ℕ) (c : ℝ) : Prop :=
  ∃ (I σ : Type) (_ : Fintype I) (_ : Fintype σ) (_ : DecidableEq σ) (D : Plan n E I σ),
    D.Valid k c ∧ D.eval = H

/-- Upper bound after j steps of the doubling recurrence. -/
def budget (k : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => c + 2
  | j+1 => 2 * 3^(2^j*k) * (budget k c j)^2 + 1

end
end TruthMines.Results.JointParityBarrier
