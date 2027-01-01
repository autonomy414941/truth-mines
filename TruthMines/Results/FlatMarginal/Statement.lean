module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A lower bound on the register that first reveals a flat ensemble

Use a completely positive map scaled so the designated pure input
states are taken to projections. After tracing out one register J,
the map must be constant on states. The first two moments of the
input ensemble control the least possible dimension of J.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

abbrev Vec (R : Type) [Fintype R] := EuclideanSpace ℂ R
abbrev Op (R : Type) [Fintype R] := Module.End ℂ (Vec R)

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

/-- Pairing of the matrix units of a pure state with a coefficient array. -/
def eval (v : I → ℂ) (A : I → I → ℂ) : ℂ :=
  ∑ i, ∑ j, v i * conj (v j) * A i j

/-- Pure input states forming a tight frame, with second moment bounded
on the orthogonal complement of the scalar matrices. The condition
applies to all complex coefficient arrays. -/
structure Ensemble (v : E → I → ℂ) (η : ℝ) : Prop where
  unit : ∀ a, ∑ i, ‖v a i‖^2 = 1
  mean : ∀ A : I → I → ℂ,
    Finset.expect Finset.univ (fun a => eval (v a) A) = Finset.expect Finset.univ (fun i => A i i)
  moment : ∀ A : I → I → ℂ,
    Finset.expect Finset.univ (fun a => ‖eval (v a) A‖^2) ≤
      (1 - η) * ‖Finset.expect Finset.univ (fun i => A i i)‖^2 +
        η * Finset.expect Finset.univ (fun j => ∑ i, ‖A i j‖^2)

/-- The linear image of the pure state with amplitudes v, from the
images B of the matrix units. -/
def output (B : I → I → Op R) (v : I → ℂ) : Op R :=
  ∑ i, ∑ j, (v i * conj (v j)) • B i j

/-- Positivity and self-adjointness of the Choi matrix in block form. -/
structure CompletelyPositive (B : I → I → Op R) : Prop where
  hermitian : ∀ i j (x y : Vec R), ⟪B i j x, y⟫_ℂ = ⟪x, B j i y⟫_ℂ
  positive : ∀ x : I → Vec R, 0 ≤ ∑ i, ∑ j, RCLike.re ⟪x i, B i j (x j)⟫_ℂ

/-- Isometric embedding into the j-th column of S tensor J. -/
def place (j : J) (x : Vec S) : Vec (S × J) :=
  WithLp.toLp 2 fun p => if p.2 = j then x p.1 else 0

/-- Partial trace over J kills the off-diagonal units and sends every
diagonal unit to the same operator Z bounded above by c times identity.
In the channel normalization, B is the channel times the common rank D
and Z is D times the fixed private marginal. -/
def Private (B : I → I → Op (S × J)) (c : ℝ) : Prop :=
  ∃ Z : Op S, (∀ x, RCLike.re ⟪x, Z x⟫_ℂ ≤ c * ‖x‖^2) ∧
    ∀ i l (x y : Vec S),
      ∑ j : J, ⟪place j x, B i l (place j y)⟫_ℂ =
        if i = l then ⟪x, Z y⟫_ℂ else 0

/-- Distinguishability after adding J forces η (c dim J)² ≥ 1. -/
def Claim.firstRegister : Prop :=
  ∀ (I S J E : Type) [Fintype I] [Fintype S] [Fintype J] [Fintype E]
    [Nonempty I] [Nonempty S] [Nonempty J] [Nonempty E]
    (v : E → I → ℂ) (B : I → I → Op (S × J)) (η c : ℝ),
    0 ≤ η → η ≤ 1 → 0 ≤ c → Ensemble v η → CompletelyPositive B →
    Private B c →
    (∀ a, (output B (v a)).IsSymmetric ∧ output B (v a) * output B (v a) = output B (v a)) →
    (∃ a b, output B (v a) ≠ output B (v b)) →
    1 ≤ η * ((Fintype.card J : ℝ) * c)^2

end TruthMines.Results.FlatMarginal
