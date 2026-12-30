module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Cross
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A contraction between two lists of branches transfers lower energy bounds.
This version keeps the commutator cost for each pair separately. A transition
block can be scalar, or a product of projections on a reference system. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Layer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι κ : Type} [Fintype ι] [Fintype κ]

def mix (T : ι → κ → E →L[ℂ] E) (z : κ → E) (i : ι) : E :=
  ∑ j, T i j (z j)

/-- A block contraction carries y to x and its adjoint carries x to y. -/
structure Transition (T : ι → κ → E →L[ℂ] E) (x : ι → E) (y : κ → E) (m : ℝ) : Prop where
  contract : ∀ z, ∑ i, ‖mix T z i‖^2 ≤ ∑ j, ‖z j‖^2
  row : ∀ i, mix T y i = x i
  col : ∀ j v, ∑ i, ⟪x i, T i j v⟫_ℂ = ⟪y j, v⟫_ℂ
  left : ∑ i, ‖x i‖^2 = m
  right : ∑ j, ‖y j‖^2 = m

def total {σ : Type} [Fintype σ] (A : σ → E →L[ℂ] E) (x : σ → E) : ℝ :=
  ∑ i, (⟪x i, A i (x i)⟫_ℂ).re

def weight (T : ι → κ → E →L[ℂ] E) (x : ι → E) (y : κ → E) (d : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, ‖x i‖ * ‖T i j (y j)‖ * d i j

end Layer

open Layer

def Claim.coherent : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ι κ : Type) [Fintype ι] [Fintype κ]
    (T : ι → κ → E →L[ℂ] E) (x : ι → E) (y : κ → E) (m : ℝ),
    Transition T x y m →
    ∀ (A : ι → E →L[ℂ] E) (B : κ → E →L[ℂ] E) (β a : ℝ) (d : ι → κ → ℝ),
      (∀ i v, (⟪v, A i v⟫_ℂ).im = 0) → (∀ j v, (⟪v, B j v⟫_ℂ).im = 0) →
      (∀ i j, Commute (T i j) (B j)) →
      (∀ i j v, β * ‖v‖^2 ≤ (⟪v, (A i + B j) v⟫_ℂ).re) →
      (∀ i j, ‖A i * B j - B j * A i‖ ≤ d i j) →
      0 ≤ a → weight T x y d ≤ 2 * a^2 * m →
      (β - 2*a) * m ≤ total A x + total B y

end
end TruthMines.Results.DistributedReadoutBarrier
